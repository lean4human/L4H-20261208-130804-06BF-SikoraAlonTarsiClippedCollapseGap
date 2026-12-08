-- trureturing-ref: 6a8f937d37846efcc7c664305f7b5038f5239c57
import Target
import D5.S3.Combinatorics.Graph.Coloring.SikoraAlonTarsiGapRefutation

open Finset MvPolynomial
open scoped BigOperators

private theorem sikoraTwoColorCross (i j : Fin 2) :
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ↔ i ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem sikoraCollapsePolynomial_two {V : Type} [Fintype V] (G : SikoraGraph V)
    (c : G.graph.Coloring (Fin 2)) :
    sikoraCollapsePolynomial G c =
      sikoraEdgeFactor (0 : Fin 2) 1 ^
        max 1 ((G.edges.filter fun e => c e.1 ≠ c e.2).card + 2 -
          (sikoraClassSize c 0 + sikoraClassSize c 1)) := by
  classical
  have hpairs :
      ((univ : Finset (Fin 2 × Fin 2)).filter fun e => e.1 < e.2) = {(0, 1)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide
  unfold sikoraCollapsePolynomial
  rw [hpairs, Finset.prod_singleton]
  simp only [sikoraMultiplicity, sikoraTwoColorCross]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨bound, hbound⟩
  apply D5.S3.Combinatorics.Graph.Coloring.SikoraAlonTarsiGapRefutation.result
  refine ⟨bound 2, ?_⟩
  intro V _ G hχ
  rcases G with ⟨edges, asymmetric⟩
  let H : SikoraGraph V := ⟨edges, asymmetric⟩
  change H.graph.chromaticNumber = 2 at hχ
  have hNonempty : Nonempty V := by
    by_contra h
    have hEmpty : IsEmpty V := not_nonempty_iff.mp h
    have hz := @SimpleGraph.chromaticNumber_eq_zero_of_isEmpty V H.graph hEmpty
    rw [hχ] at hz
    exact (by decide : (2 : ℕ∞) ≠ 0) hz
  obtain ⟨f, hleast, hgap⟩ := @hbound V inferInstance hNonempty H 2 hχ
  refine ⟨f, hleast, ?_⟩
  unfold sikoraCollapseCorrection at hgap
  simp only [sikoraCollapsePolynomial_two] at hgap
  exact hgap
