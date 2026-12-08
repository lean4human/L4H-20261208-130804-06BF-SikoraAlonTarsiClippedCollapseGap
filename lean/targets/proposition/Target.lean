import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

open Finset MvPolynomial
open scoped BigOperators

/-- Each edge of a finite simple graph is stored in one of its two orientations. -/
structure SikoraGraph (V : Type) where
  edges : Finset (V × V)
  asymmetric : ∀ u v, (u, v) ∈ edges → (v, u) ∉ edges

def SikoraGraph.graph {V : Type} (G : SikoraGraph V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ G.edges

noncomputable def sikoraEdgeFactor {V : Type} (u v : V) : MvPolynomial V ℤ :=
  X u - X v

noncomputable def sikoraCliquePolynomial {V : Type} {k : ℕ} (j : Fin k → V) :
    MvPolynomial V ℤ :=
  ∏ e ∈ (univ : Finset (Fin k × Fin k)).filter (fun e => e.1 < e.2),
    sikoraEdgeFactor (j e.1) (j e.2)

/-- Graph polynomial of the join with a clique of size `k`. -/
noncomputable def sikoraJoinPolynomial {V : Type} [Fintype V] (G : SikoraGraph V) (k : ℕ) :
    MvPolynomial (V ⊕ Fin k) ℤ :=
  (∏ e ∈ G.edges, sikoraEdgeFactor (Sum.inl e.1) (Sum.inl e.2)) *
    (∏ v : V, ∏ j : Fin k, sikoraEdgeFactor (Sum.inl v) (Sum.inr j)) *
    sikoraCliquePolynomial Sum.inr

def sikoraHasBound {V : Type} (p : MvPolynomial V ℤ) (d : ℕ) : Prop :=
  ∃ a : V →₀ ℕ, (∀ v, a v < d) ∧ p.coeff a ≠ 0

noncomputable def sikoraAlonTarsi {V : Type} (p : MvPolynomial V ℤ) : ℕ :=
  sInf {d | sikoraHasBound p d}

noncomputable def sikoraClassSize {V : Type} [Fintype V] {G : SikoraGraph V} {χ : ℕ}
    (c : G.graph.Coloring (Fin χ)) (i : Fin χ) : ℕ :=
  (univ.filter fun v => c v = i).card

noncomputable def sikoraMultiplicity {V : Type} [Fintype V] {χ : ℕ} (G : SikoraGraph V)
    (c : G.graph.Coloring (Fin χ)) (i j : Fin χ) : ℕ :=
  let cross := (G.edges.filter fun e =>
    (c e.1 = i ∧ c e.2 = j) ∨ (c e.1 = j ∧ c e.2 = i)).card
  max 1 (cross + 2 - (sikoraClassSize c i + sikoraClassSize c j))

/-- Every pair of classes contributes its clipped number of parallel edges. -/
noncomputable def sikoraCollapsePolynomial {V : Type} [Fintype V] {χ : ℕ} (G : SikoraGraph V)
    (c : G.graph.Coloring (Fin χ)) : MvPolynomial (Fin χ) ℤ :=
  ∏ e ∈ (univ : Finset (Fin χ × Fin χ)).filter (fun e => e.1 < e.2),
    sikoraEdgeFactor e.1 e.2 ^ sikoraMultiplicity G c e.1 e.2

/-- At the chromatic number, surjective proper colorings label all optimal partitions. -/
noncomputable def sikoraCollapseCorrection {V : Type} [Fintype V] (G : SikoraGraph V)
    (χ : ℕ) : ℕ :=
  sSup {n | ∃ c : G.graph.Coloring (Fin χ), Function.Surjective c ∧
    n = sikoraAlonTarsi (sikoraCollapsePolynomial G c) - χ}

/-- Question 9.2 asks for a single bound function of the chromatic number. -/
def wishpool_target_prop : Prop :=
  ∃ bound : ℕ → ℕ, ∀ (V : Type) [Fintype V] [Nonempty V] (G : SikoraGraph V) (χ : ℕ),
    G.graph.chromaticNumber = ↑χ →
    ∃ f : ℕ, IsLeast {k | IsLeast {d | sikoraHasBound (sikoraJoinPolynomial G k) d} (χ + k)} f ∧
      |(f : ℤ) - (sikoraCollapseCorrection G χ : ℤ)| ≤ (bound χ : ℤ)
