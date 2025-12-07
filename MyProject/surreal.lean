import Mathlib.Tactic.Linarith
import Mathlib.Data.List.MinMax
import MyProject.game
--- Now we can define surreal numbers as a subtype of games satisfying the surreal number property

open Game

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
