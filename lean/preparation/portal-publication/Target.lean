import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Data.List.Chain

abbrev Plane77 := EuclideanSpace ℝ (Fin 2)
abbrev Space77 := EuclideanSpace ℝ (Fin 3)

def vertices77 (V : Set Space77) : Prop :=
  V.Finite ∧ (interior (convexHull ℝ V)).Nonempty ∧
  ∀ v ∈ V, v ∉ convexHull ℝ (V \ {v})

def disk77 : Set Plane77 := {p | ∀ i, 0 ≤ p i ∧ p i ≤ 1}

noncomputable def flip77 (p : Plane77) : Plane77 := !₂[p 1, p 0]

def development77 (V : Set Space77) (X : Plane77 → Space77) (Y : Plane77 → Plane77) : Prop :=
  X '' disk77 = frontier (convexHull ℝ V) ∧
  V ⊆ X '' frontier disk77 ∧
  (∀ a ∈ disk77, ∀ b ∈ disk77,
    X a = X b ↔ a = b ∨ (a ∈ frontier disk77 ∧ b = flip77 a)) ∧
  (∀ a ∈ interior disk77, ∀ b ∈ disk77, Y a = Y b → a = b) ∧
  ∃ C : Set (Set Plane77), C.Finite ∧ ⋃₀ C = disk77 ∧
    ∀ T ∈ C, (interior T).Nonempty ∧
      (∃ a b c : Plane77, T = convexHull ℝ {a,b,c}) ∧
      (∃ F : Plane77 →ᵃ[ℝ] Space77, Set.EqOn X F T) ∧
      (∃ F : Plane77 →ᵃ[ℝ] Plane77, Set.EqOn Y F T) ∧
      ∀ a ∈ T, ∀ b ∈ T, dist (X a) (X b) = dist (Y a) (Y b)

def edge77 (V : Set Space77) (v w : Space77) : Prop :=
  v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ ∃ L : Space77 →ₗ[ℝ] ℝ, ∃ k : ℝ,
    ∀ x ∈ V, L x ≤ k ∧ (L x = k ↔ x = v ∨ x = w)

def path77 (V : Set Space77) : Prop :=
  ∃ l : List Space77, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ V) ∧ l.IsChain (edge77 V)

def edgeZipper77 (V : Set Space77) : Prop :=
  ∃ X Y, development77 V X Y ∧ ∀ a ∈ frontier disk77,
    ∃ v w, edge77 V v w ∧ X a ∈ convexHull ℝ {v,w}

def rhombic77 : Set Space77 :=
  {v | (∀ i, v i = 1 ∨ v i = -1) ∨
    ∃ i, (v i = 2 ∨ v i = -2) ∧ ∀ j, j ≠ i → v j = 0}

def wishpool_target_prop : Prop :=
  vertices77 rhombic77 ∧ ¬ path77 rhombic77 ∧ ¬ edgeZipper77 rhombic77