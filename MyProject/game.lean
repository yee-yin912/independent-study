import Mathlib.Tactic.Linarith
import Mathlib.Data.List.MinMax

-- To be able to define surreal numbers in lean, we first need to define combinatorial games.
-- We do this in a separate file `game.lean` to keep things organized.

-- Define the basic structure of combinatorial games
-- A game consists of a list of left and right options, each of which is itself a game.
-- This is a recursive definition.
inductive Game where  --inductive type: list all constructors to define
  | mk : List Game → List Game → Game -- mk: function := constructor

open Game

-- Define functions to access left and right moves of a game
-- game g is obtained with mk left right, we use pattern matching to extract left and right
def Game.leftMoves (g : Game) : List Game :=
  match g with
  | mk left _ => left

def Game.rightMoves (g : Game) : List Game :=
  match g with
  | mk _ right => right

-- The recursive structure of games requires us to define some basic games to begin with
def zero : Game := mk [] []
def minus_one : Game := mk [] [zero]
def one : Game := mk [zero] []
def half : Game := mk [zero] [one]
def two : Game := mk [one] []
-- from these basic games, we can build more complex games using mk
-- more complex means we need define more games to define it

-- the ≤ relation also exists on games
-- it is defined recursively as on surreal numbers
-- so we need to define a measure to ensure termination of the recursion

-- Define the birthday of a game, which is a measure of its complexity
-- more complex means it needs more steps to reach the terminal position
def Game.birthday (g : Game) : Nat :=
  match g with
  | mk L R =>
    let bL := L.map birthday -- Map left options to a birthday list
    let bR := R.map birthday -- Map right options to a birthday list
    -- take the maximum of combination of the birthdays of left and right options and add 1
    (bL ++ bR).maximum.getD 0 + 1 -- If there are no options, birthday is 0

-- Examples of birthdays
#eval birthday zero
#eval birthday two -- 3
#eval birthday half -- 3

-- proof of some properties about birthdays

lemma list_maximum_is_none_then_is_empty (a : List ℕ) (non : a.maximum = none) : a = [] := by
  -- Prove by cases on the list
  cases a with
  | nil => rfl -- empty list case  rfl: definitionally equal
  | cons hd tl => -- non-empty list case: hd :: tl  hd: head element, tl: tail list
    have ne_none : (hd :: tl).maximum ≠ none := by
      apply List.maximum_ne_bot_of_ne_nil -- non-empty list has maximum ≠ none
      --the theorem change goal to hd :: tl ≠ []
      intro h -- assume hd :: tl = []
      contradiction
    contradiction

lemma elt_leq_max (a : List ℕ) (s : ℕ) (h : s ∈ a) : s ≤ a.maximum.getD 0 := by
    -- Prove by cases on the maximum
    match max : a.maximum with
    | none => -- Case: maximum is none
      have a_empty : a = [] := by
        apply list_maximum_is_none_then_is_empty a max
      rw [a_empty] at h -- rewrite h using a = []
      contradiction -- contradiction since s ∈ [] is false
    | some m =>
      simp [Option.getD_some] -- simplify a.maximum.getD to m
      -- simplify the goal to s ≤ m
      exact List.le_of_mem_argmax h max -- use le_of_mem_argmax to conclude s ≤ m


lemma birthday_lt_left (g : Game) (l : Game) (h : l ∈ g.leftMoves) :
    birthday l < birthday g := by
  cases g with
  | mk L R =>
    simp [leftMoves] at h -- simplify h using leftMoves definition
    simp [birthday] -- simplify birthday definition
    let b := List.map birthday L ++ List.map birthday R -- combine birthdays
    change birthday l < b.maximum.getD 0 + 1 -- change goal to this form
    have h_mem_b : l.birthday ∈ b := by
      apply List.mem_append_left -- change goal to show l.birthday is in the appended list
      --i.e. List.map birthday L
      apply List.mem_map.mpr -- change goal to show there exists an element in L
      --mapping to l.birthday
      use l -- l itself maps to l.birthday
    have a : l.birthday ≤ b.maximum.getD 0 := by -- prove l.birthday ≤ maximum of b
      apply elt_leq_max b l.birthday h_mem_b
    linarith -- use linear arithmetic to conclude l.birthday < birthday g

lemma birthday_lt_right (g : Game) (r : Game) (h : r ∈ g.rightMoves) :
    birthday r < birthday g := by
  cases g with
  | mk L R =>
    simp [rightMoves] at h -- simplify h using rightMoves definition
    simp [birthday]   -- simplify birthday definition
    let b := List.map birthday L ++ List.map birthday R -- combine birthdays
    change birthday r < b.maximum.getD 0 + 1  -- change goal to this form
    have h_mem_b : r.birthday ∈ b := by
      apply List.mem_append_right  -- change goal to show r.birthday is in the appended list
      --i.e. List.map birthday R
      apply List.mem_map.mpr  -- change goal to show there exists an element in R
      --mapping to r.birthday
      use r   -- r itself maps to r.birthday
    have aaa : r.birthday ≤ b.maximum.getD 0 := by  -- prove r.birthday ≤ maximum of b
      apply elt_leq_max b r.birthday h_mem_b
    linarith -- use linear arithmetic to conclude r.birthday < birthday g

-- Now we can define the ≤ relation on games using the birthday measure for recursion

def Game.le (g h : Game) : Prop :=
    (∀ g_l ∈ g.leftMoves, ¬(le h g_l)) ∧ (∀ h_r ∈ h.rightMoves, ¬(le h_r g))
termination_by (birthday g + birthday h) -- measure for recursion
decreasing_by
  -- Prove termination for the first recursive call: `le h g_l`
  · have xl : g_l ∈ g.leftMoves := by assumption
    rw [add_comm h.birthday g_l.birthday] -- swap the order of addition to apply add_lt_add_right
    apply Nat.add_lt_add_right
    exact birthday_lt_left g g_l xl
  -- Prove termination for the second recursive call: `le h_r g`
  · have xr : h_r ∈ h.rightMoves := by assumption
    rw [add_comm h_r.birthday g.birthday] -- swap the order of addition to apply add_lt_add_left
    apply Nat.add_lt_add_left
    exact birthday_lt_right h h_r xr

--- Define the < relation on games using the ≤ relation

def Game.lt (g h : Game) : Prop := le g h ∧ ¬(le h g)

--- Define equality on games using the ≤ relation

def Game.eq (g h : Game) : Prop :=
  le g h ∧ le h g

-- Prove some basic properties about ≤, <, and = on games

theorem zero_leq_zero : le zero zero := by
    unfold le
    constructor
    · -- Prove `∀ z_l ∈ zero.leftMoves, ¬(le zero z_l)`
      intro z_l h
      cases h -- cases analysis on h: z_l ∈ []
      -- there are no left moves for zero, so there is no such h
      -- lean automatically concludes this case
    · -- Prove `∀ z_r ∈ zero.rightMoves, ¬(le z_r zero)`
      intro z_r h
      cases h -- cases analysis on h: z_r ∈ []
      -- there are no right moves for zero, so there is no such h
      -- lean automatically concludes this case

theorem zero_leq_one : le zero one := by
  unfold le
  constructor
  · -- Prove `∀ z_l ∈ zero.leftMoves, ¬(le zero z_l)`
    intro z_l zero_left
    cases zero_left -- cases analysis on zero_left: z_l ∈ []
    -- there are no left moves for zero, so there is no such zero_left
    -- lean automatically concludes this case
  · -- Prove `∀ o_r ∈ one.rightMoves, ¬(le o_r zero)`
    intro o_r one_right
    cases one_right -- cases analysis on one_right: o_r ∈ []
    -- there are no right moves for one, so there is no such one_right
    -- lean automatically concludes this case

theorem one_not_leq_zero : ¬(le one zero) := by
  intro h_le -- assume le one zero
  unfold le at h_le
  let h_not_le_zero_zero := h_le.1 zero (by simp [one, leftMoves])
  exact h_not_le_zero_zero zero_leq_zero

theorem half_leq_one : le half one := by
  unfold le
  constructor
  · -- Prove `∀ half_l ∈ half.leftMoves, ¬(le one half_l)`
    intro h_l half_left
    simp only [half, leftMoves, List.mem_singleton] at half_left
    subst half_left -- h_l = zero
    exact one_not_leq_zero
  · -- Prove `∀ one_r ∈ one.rightMoves, ¬(le one_r half)`
    intro o_r one_right
    cases one_right -- cases analysis on one_right: o_r ∈ []
    -- there are no right moves for one, so there is no such one_right
    -- lean automatically concludes this case


theorem zero_lth_one : lt zero one := by
  unfold lt
  constructor
  · -- Prove `le zero one`
    exact zero_leq_one
  · -- Prove `¬(le one zero)`
    exact one_not_leq_zero

-- zero' is another representation of zero
def zero' : Game := mk [minus_one] [one]

theorem zero_zero'_eq : eq zero zero' := by
  unfold eq
  constructor
  · -- Prove `zero ≤ zero'`
    unfold le
    constructor
    · -- Prove `∀ z_l ∈ zero.leftMoves, ¬(le zero' z_l)`
      intro z_l zero_left
      cases zero_left
    · -- Prove `∀ z'_r ∈ zero'.rightMoves, ¬(le z'_r zero)`
      intro z_r zero'_right
      simp only [zero', rightMoves, List.mem_singleton] at zero'_right
      subst zero'_right -- z_r = one
      exact one_not_leq_zero
  · -- Prove `zero' ≤ zero`
    unfold le
    constructor
    · -- Prove `∀ z'_l ∈ zero'.leftMoves, ¬(le zero z'_l)`
      intro z'_l zero'_left
      simp only [zero', leftMoves, List.mem_singleton] at zero'_left
      subst z'_l -- z'_l = minus_one
      -- Prove `¬(le zero minus_one)`
      intro h_le_zero_neg_one -- assume le zero minus_one
      unfold le at h_le_zero_neg_one
      have h_not_le_zero_zero := h_le_zero_neg_one.2 zero (by simp [minus_one, rightMoves])
      exact h_not_le_zero_zero zero_leq_zero
    · -- Prove `∀ z_r ∈ zero.rightMoves, ¬(le z_r zero')`
      intro z_r zero_right
      cases zero_right

  -- now we check the well-definedness of ≤ on games

  -- we use induction to prove reflexivity
  -- the proof requires the birthday measure for termination
  def R : Game → Game → Prop := fun y x => birthday y < birthday x
  lemma wf_R : WellFounded R := InvImage.wf birthday wellFounded_lt
  -- wellFounded_lt: < is well-founded on Nat
  -- InvImage.wf: if < is well-founded on Nat, then R is well-founded on Game
  -- because birthday maps Game to Nat

theorem x_le_x : ∀ (x : Game), le x x := by
  intro x
  apply wf_R.induction x
  intro x IH
  unfold le
  constructor
  · -- Prove `∀ l ∈ x.leftMoves, ¬(le x l)`
    intro l hl
    -- Assume `le x l` for contradiction.
    intro h_contra
    -- From the definition of `le`, `h_contra` implies `∀ l' ∈ x.leftMoves, ¬(le l l')`.
    unfold Game.le at h_contra
    have h_neg_le_l_l' : ∀ l' ∈ x.leftMoves, ¬(le l l') := h_contra.1
    -- Since `l` itself is a left move (`hl`), we can specialize the above to `l`.
    have h_neg_le_l_l := h_neg_le_l_l' l hl
    -- Now, we use the induction hypothesis on `l`.
    -- We know `birthday l < birthday x` from the lemma `birthday_lt_left`.
    have h_birthday_lt : R l x := birthday_lt_left x l hl
    -- This allows us to apply the induction hypothesis `IH` to `l`.
    have h_le_l_l := IH l h_birthday_lt
    -- We have derived `le l l` and `¬(le l l)`, a contradiction.
    contradiction
  · -- Prove `∀ r ∈ x.rightMoves, ¬(le r x)`
    intro r hr
    -- Assume `le r x` for contradiction.
    intro h_contra
    -- From the definition of `le`, `h_contra` implies `∀ r' ∈ x.rightMoves, ¬(le r' r)`.
    unfold Game.le at h_contra
    have h_neg_le_r'_r : ∀ r' ∈ x.rightMoves, ¬(le r' r) := h_contra.2
    -- Since `r` is a right move (`hr`), we specialize to `r`.
    have h_neg_le_r_r := h_neg_le_r'_r r hr
    -- Now, we use the induction hypothesis on `r`.
    -- We know `birthday r < birthday x` from the lemma `birthday_lt_right`.
    have h_birthday_lt : R r x := birthday_lt_right x r hr
    -- We can apply the induction hypothesis `IH` to `r`.
    have h_le_r_r := IH r h_birthday_lt
    -- We have derived `le r r` and `¬(le r r)`, a contradiction.
    contradiction

 theorem x_eq_x : ∀ (x : Game), eq x x := by
  intro x
  unfold eq
  constructor
  · -- Prove `le x x`
    exact x_le_x x
  · -- Prove `le x x`
    exact x_le_x x


-- we use induction to prove transitivity

-- For (x.1, x.2, x.3), prove x.1 ≤ x.2 and x.2 ≤ x.3 implies x.1 ≤ x.3
-- The proof requires induction on the sum of birthdays of three games
-- Since wf_T.induction requires a single argument, we define a structure TriGame
-- to hold three games.
structure TriGame where
  a : Game
  b : Game
  c : Game

def zero_triple : TriGame := {a := zero, b := zero, c := zero}
#check zero_triple.1 -- Game

def T : TriGame → TriGame → Prop :=
  fun a b => birthday a.1 + birthday a.2 + birthday a.3 < birthday b.1 + birthday b.2 + birthday b.3
lemma wf_T : WellFounded T :=
  InvImage.wf (fun s : TriGame => birthday s.1 + birthday s.2 + birthday s.3) wellFounded_lt

theorem Game.le_trans1 : ∀ (x : TriGame) ,
  (le x.a x.b) ∧ (le x.b x.c) → le x.a x.c := by
  intro x
  apply wf_T.induction x
  intro y IH h_le
  have h_ab := h_le.1
  have h_bc := h_le.2
  unfold le
  constructor
  · -- Prove `∀ y_a_l ∈ y.a.leftMoves, ¬(le y.c y_a_l)`
    intro y_a_l h_y_a_l
    -- Assume `le y.c y.a_l` for contradiction.
    intro h_contra
    -- we want to use the induction hypothesis on (y.b, y.c, y.a_l)
    -- so we need to show that the birthday sum decreases
    have h_birthday_sum_lt :
      T {a := y.b, b := y.c, c := y_a_l} y :=
      by
        simp [T]
        have := birthday_lt_left y.a y_a_l h_y_a_l
        linarith --- use linear arithmetic to show the sum decreases
    have h_le_yb_ya_l : le y.b y_a_l := by
       apply IH {a := y.b, b := y.c, c := y_a_l} h_birthday_sum_lt
       -- our goal now is to prove (le y.b y.c) ∧ (le y.c y_a_l)
       exact ⟨h_bc, h_contra⟩
    unfold le at h_ab
    have h_neg_le_yb_ya_l := h_ab.1 y_a_l h_y_a_l
    contradiction
  ·-- Prove `∀ y_c_r ∈ y.c.rightMoves, ¬(le y_c_r y.a)`
    intro y_c_r h_y_c_r
    -- Assume `le y_c_r y.a` for contradiction.
    intro h_contra
    -- we want to use the induction hypothesis on (y.c_r, y.a, y.b)
    -- so we need to show that the birthday sum decreases
    have h_birthday_sum_lt :
      T {a := y_c_r, b := y.a, c := y.b} y :=
      by
        simp [T]
        have := birthday_lt_right y.c y_c_r h_y_c_r
        linarith --- use linear arithmetic to show the sum decreases
    have h_le_yc_r_yb :
       le y_c_r y.b :=
       by
       apply IH {a := y_c_r, b := y.a, c := y.b} h_birthday_sum_lt
       -- our goal now is to prove (le y.c_r y.a) ∧ (le y.a y.b)
       exact ⟨h_contra, h_ab⟩
    unfold le at h_bc
    have h_neg_le_yc_r_yb := h_bc.2 y_c_r h_y_c_r
    contradiction

-- now we can go back to three separate games

theorem Game.le_trans : ∀ x y z : Game , (le x y) ∧ (le y z) → le x z :=
by
  intro x y z habc
  let tri : TriGame := {a := x, b := y, c := z}
  apply Game.le_trans1 tri habc

--- Now we can define surreal numbers as a subtype of games satisfying the surreal number property

def IsSurreal (g : Game) : Prop :=
  (∀ g_l ∈ g.leftMoves, ∀ g_r ∈ g.rightMoves, ¬(le g_r g_l)) ∧
  (∀ g_l ∈ g.leftMoves, IsSurreal g_l) ∧ (∀ g_r ∈ g.rightMoves, IsSurreal g_r)
-- we need to use the birthday measure to ensure termination of the recursion
termination_by g.birthday
decreasing_by
  · have xl : g_l ∈ g.leftMoves := by assumption
    apply birthday_lt_left g g_l xl
  · have xr : g_r ∈ g.rightMoves := by assumption
    apply birthday_lt_right g g_r xr


def Surreal := { g : Game // IsSurreal g }

-- Caution: g is a surreal number type, but g.left and g.right are
-- just list of games satisfying IsSurreal (rather than list of surreals).
-- we can use the coercion to convert Surreal to Game
instance : Coe Surreal Game where
  coe := Subtype.val
def Surreal.left (s : Surreal) : List Game := s.val.leftMoves
def Surreal.right (s : Surreal) : List Game := s.val.rightMoves
def Surreal.le (s t : Surreal) : Prop := Game.le (s.val) (t.val)
def Surreal.lt (s t : Surreal) : Prop := Game.lt (s.val) (t.val)
def Surreal.birthday (s : Surreal) : Nat := s.val.birthday

-- Prove that zero is a surreal number
lemma isSurreal_zero : IsSurreal zero := by -- the zero is a game
  unfold IsSurreal
  constructor
  · -- Prove `∀ z_l ∈ zero.leftMoves, ∀ z_r ∈ zero.rightMoves, ¬(le z_r z_l)`
    simp [zero, Game.leftMoves, Game.rightMoves]
    -- there are no left or right moves for zero, so there is no such z_l or z_r
  · constructor
    · -- Prove `∀ z_l ∈ zero.leftMoves, IsSurreal z_l`
      simp [zero, Game.leftMoves]  -- there are no left moves for zero, so there is no such z_l
    · -- Prove `∀ z_r ∈ zero.rightMoves, IsSurreal z_r`
      simp [zero, Game.rightMoves]  -- there are no right moves for zero, so there is no such z_r
def sr_zero : Surreal := ⟨zero, isSurreal_zero⟩ -- sr_zero is the surreal number zero
#check sr_zero.val -- Game
#check sr_zero.property -- IsSurreal sr_zero

--- the well-definedness of ≤ on games implies the well-definedness of ≤ on surreal numbers

theorem Surreal.le_refl (x : Surreal) : Surreal.le x x := by
  unfold Surreal.le
  apply x_le_x x.val

theorem Surreal.le_trans : ∀ x y z : Surreal ,
  (Surreal.le x y) ∧ (Surreal.le y z) → Surreal.le x z := by
  unfold Surreal.le
  intro x y z h_le
  exact Game.le_trans x.val y.val z.val h_le

-- surreal numbers also have some unique properties

def S : Surreal → Surreal → Prop := fun y x => birthday y < birthday x
lemma wf_S : WellFounded S :=
  InvImage.wf (fun s : Surreal => birthday s) wellFounded_lt


-- Prove that for any surreal number x = {xl ∈ XL | xr ∈ XR}, xl < x and x < xr
-- The proof requires the fact that x is surreal.
-- This is an exercise. The solution is given below.
theorem xL_x_xR : ∀ (x : Surreal),
  (∀ x_l ∈ x.left, x_l.lt x.val) ∧ (∀ x_r ∈ x.right, x.val.lt x_r) := by
  intro x
  apply wf_S.induction x
  intro y IH
  have h_props := y.property
  unfold IsSurreal at h_props
  rcases h_props with ⟨ h_no_cross, h_L_surreal, h_R_surreal ⟩
  constructor
  · -- (Goal 1: ∀ y_l ∈ y.left, lt y_l y.val)
    intro y_l h_y_l
    unfold Game.lt
    constructor
    · -- (Goal 1.1: le y_l y.val)
      unfold Game.le
      constructor
      · -- (Goal 1.1.1: '∀ y_l_l ∈ y_l.left, ¬(le y.val y_l_l)')
        intro y_l_l h_y_l_l
        intro h_contra --assume le y.val y_l_l
        have h_yl_surreal : IsSurreal y_l :=
        by
          exact h_L_surreal y_l h_y_l
        have ⟨ h_IH_L, _ ⟩ := IH ⟨y_l, h_yl_surreal⟩ (birthday_lt_left y.val y_l h_y_l)
        have h_yl_l_lt_yl : y_l_l.lt y_l :=
        by
          exact h_IH_L y_l_l h_y_l_l
        unfold Game.lt at h_yl_l_lt_yl
        have h_le_yll_yl : y_l_l.le y_l :=
        by
          exact h_yl_l_lt_yl.1
        have h_trans : y.val.le y_l :=
        by
          exact Game.le_trans y.val y_l_l y_l ⟨h_contra, h_le_yll_yl⟩
        unfold Game.le at h_trans
        have h_not_le_yl_yl := h_trans.1 y_l h_y_l
        have h_le_y1_y1 := x_le_x y_l
        contradiction

      · -- (Goal 1.1.2: '∀ y_r ∈ y.right, ¬(le y_r y_l)')
        intro y_r h_y_r
        intro h_contra --assume le y_r y_l
        have h_not_le_yr_yl := h_no_cross y_l h_y_l y_r h_y_r
        contradiction

    · -- (Goal 1.2: ¬(le y.val y_l))
      intro h_contra -- assume le y.val y_l
      unfold le at h_contra
      have h_not_le_yl_yl := h_contra.1 y_l h_y_l
      have h_le_yl_yl := x_le_x y_l
      contradiction

  · -- (Goal 2: ∀ y_r ∈ y.right, lt y.val y_r)
    intro y_r h_y_r
    unfold Game.lt
    constructor
    · -- (Goal 2.1: le y.val y_r)
      unfold Game.le
      constructor
      · -- (Goal 2.1.1: '∀ y_l ∈ y.left, ¬(le y_r y_l)')
        intro y_l h_y_l
        intro h_contra --assume le y_r y_l
        have h_not_le_yr_yl := h_no_cross y_l h_y_l y_r h_y_r
        contradiction

      · -- (Goal 2.1.2: '∀ y_r_r ∈ y_r.right, ¬(le y_r_r y.val)')
        intro y_r_r h_y_r_r
        intro h_contra --assume le y_r_r y.val
        have h_yr_surreal : IsSurreal y_r :=
        by
          exact h_R_surreal y_r h_y_r
        have ⟨ _, h_IH_R ⟩ := IH ⟨y_r, h_yr_surreal⟩ (birthday_lt_right y.val y_r h_y_r)
        have h_yr_lt_yr_r : y_r.lt y_r_r :=
        by
          exact h_IH_R y_r_r h_y_r_r
        unfold Game.lt at h_yr_lt_yr_r
        have h_le_yr_yrr : y_r.le y_r_r :=
        by
          exact h_yr_lt_yr_r.1
        have h_trans : y_r.le y.val :=
        by
          exact Game.le_trans y_r y_r_r y.val ⟨h_le_yr_yrr, h_contra⟩
        unfold Game.le at h_trans
        have h_not_le_yr_yr := h_trans.2 y_r h_y_r
        have h_le_yr_yr := x_le_x y_r
        contradiction

    · -- (Goal 2.2: ¬(le y_r y.val))
      intro h_contra -- assume le y_r y.val
      unfold le at h_contra
      have h_not_le_yl_yl := h_contra.2 y_r h_y_r
      have h_le_yr_yr := x_le_x y_r
      contradiction

theorem comparability : ∀(x y : Surreal) ,
  (¬(x.le y)) → y.le x := by
  intro x y
  intro H_not_le_x_y
  unfold Surreal.le Game.le
  constructor
  · -- (Goal 1: ∀ y_l ∈ y.left, ¬(x.val.le y_l))
    intro y_l h_y_l
    intro h_contra --assume x.val.le y_l
    have h_lt_yl_y : y_l.lt y.val :=
    by
      exact (xL_x_xR y).1 y_l h_y_l
    have h_le_yl_y : y_l.le y.val :=
    by
      unfold lt at h_lt_yl_y
      exact h_lt_yl_y.1
    have h_le_x_y : x.val.le y.val :=
    by
      exact Game.le_trans x.val y_l y.val ⟨ h_contra, h_le_yl_y ⟩
    have h_not_le_x_y : ¬(x.val.le y.val) :=
    by
      exact H_not_le_x_y
    contradiction
  · -- (Goal 2: ∀ x_r ∈ x.right, ¬(x_r.le y.val))
    intro x_r h_x_r
    intro h_contra --assume x_r.le y.val
    have h_lt_x_xr : x.val.lt x_r :=
    by
      exact (xL_x_xR x).2 x_r h_x_r
    have h_le_x_xr : x.val.le x_r :=
    by
      unfold lt at h_lt_x_xr
      exact h_lt_x_xr.1
    have h_le_x_y : x.val.le y.val :=
    by
      exact Game.le_trans x.val x_r y.val ⟨ h_le_x_xr, h_contra⟩
    have h_not_le_x_y : ¬(x.val.le y.val) :=
    by
      exact H_not_le_x_y
    contradiction

theorem not_le_iff_lt (x y : Surreal) : x.lt y ↔ ¬(y.le x) := by
  constructor
  · -- Goal 1 : lt x y → ¬(le y x)
    intro h_lt
    unfold Surreal.lt at h_lt
    exact h_lt.2

  · -- Goal 2 : ¬(le y x) → lt x y
    intro h_not_le
    unfold Surreal.lt
    constructor
    · -- Goal 1 : le x y
      apply comparability y x
      exact h_not_le
    · -- Goal 2 : ¬(le y x)
      exact h_not_le

theorem Surreal.lt_trans (x y z : Surreal) :
  x.lt y ∧ y.lt z → x.lt z := by
  intro h
  have h_xy := h.1
  have h_yz := h.2
  unfold Surreal.lt
  constructor
  · -- Goal 1: le x z
    have h_x_le_y := h_xy.1
    have h_y_le_z := h_yz.1
    apply Surreal.le_trans x y z
    exact ⟨h_x_le_y, h_y_le_z⟩

  · -- Goal 2: ¬(le z x)
    intro h_contra --assume le z x
    have h_x_le_y := h_xy.1
    have h_z_le_y : z.le y := by
      apply Surreal.le_trans z x y
      exact ⟨h_contra, h_x_le_y⟩
    have h_z_not_le_y := h_yz.2
    contradiction
