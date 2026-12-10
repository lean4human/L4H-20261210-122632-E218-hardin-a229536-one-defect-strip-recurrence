import Mathlib

/-- Row pairs linked across two consecutive columns, oriented left to right. -/
def hardinA229536Between : Finset (Fin 3 × Fin 3) :=
  {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)}

/-- Count the monochromatic links between two adjacent columns. -/
def hardinA229536ColumnDefects (left right : Fin 3 → Fin 3) : ℕ :=
  (hardinA229536Between.filter fun e => left e.1 = right e.2).card

def hardinA229536TailDefects : (Fin 3 → Fin 3) → List (Fin 3 → Fin 3) → ℕ
  | _, [] => 0
  | left, right :: rest =>
      hardinA229536ColumnDefects left right + hardinA229536TailDefects right rest

def hardinA229536Defects : List (Fin 3 → Fin 3) → ℕ
  | [] => 0
  | first :: rest => hardinA229536TailDefects first rest

/-- Every smaller color has already occurred at a cell earlier in row-major order. -/
def hardinA229536Canonical {n : ℕ} (A : Fin 3 × Fin n → Fin 3) : Prop :=
  let rowMajor : LinearOrder (Fin 3 × Fin n) :=
    LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
  ∀ i b, b < A i → ∃ j, @LT.lt (Fin 3 × Fin n) rowMajor.toLT j i ∧ A j = b

noncomputable def hardinA229536Count (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun A : Fin 3 × Fin n → Fin 3 =>
    hardinA229536Defects (List.ofFn fun j i => A (i, j)) = 1 ∧
      hardinA229536Canonical A).card

/-- A229536, first FORMULA line. The leading index k + 9 ranges over all widths at least nine. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ,
    (hardinA229536Count (k + 9) : ℤ) =
      6 * hardinA229536Count (k + 8) - 1 * hardinA229536Count (k + 7) -
        28 * hardinA229536Count (k + 6) - 4 * hardinA229536Count (k + 5) +
        16 * hardinA229536Count (k + 4) - 4 * hardinA229536Count (k + 3)
