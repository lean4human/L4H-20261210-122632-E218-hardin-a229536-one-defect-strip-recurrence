-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229536Strip

open D5.S3.StatisticalMechanics.Potts.CrossedStripDefects
open D5.S3.StatisticalMechanics.Potts.StripDefects

private theorem hardinA229536NoInternalDefects (p : Fin 3 → Fin 3) :
    DefectTransfer.bondDefects HardinA229536Strip.horizontal p p = 0 := by
  simp [HardinA229536Strip.horizontal, HardinA229588Strip.horizontal,
    DefectTransfer.bondDefects]

private theorem hardinA229536TailMatches (ps : List (Fin 3 → Fin 3)) (p : Fin 3 → Fin 3) :
    hardinA229536TailDefects p ps =
      DefectTransfer.tailDefects HardinA229536Strip.horizontal HardinA229536Strip.between p ps := by
  induction ps generalizing p with
  | nil => rfl
  | cons r rs ih =>
    have betweenMatches : hardinA229536ColumnDefects p r =
        DefectTransfer.bondDefects HardinA229536Strip.between p r := rfl
    simp only [hardinA229536TailDefects, DefectTransfer.tailDefects, betweenMatches,
      hardinA229536NoInternalDefects, Nat.add_zero, ih]

private theorem hardinA229536DefectsMatch (ps : List (Fin 3 → Fin 3)) :
    hardinA229536Defects ps =
      DefectTransfer.defects HardinA229536Strip.horizontal HardinA229536Strip.between ps := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    simp only [hardinA229536Defects, DefectTransfer.defects, hardinA229536NoInternalDefects,
      Nat.zero_add, hardinA229536TailMatches]

private theorem hardinA229536CountMatches (n : ℕ) :
    hardinA229536Count n = HardinA229536Strip.a n := by
  classical
  unfold hardinA229536Count HardinA229536Strip.a
  apply congrArg Finset.card
  apply Finset.ext
  intro A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hardinA229536DefectsMatch] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro k
  simpa only [hardinA229536CountMatches] using HardinA229536Strip.result k
