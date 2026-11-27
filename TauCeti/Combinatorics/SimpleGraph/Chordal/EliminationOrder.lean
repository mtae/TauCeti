/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.NatCard
public import TauCeti.Combinatorics.SimpleGraph.Chordal.Simplicial

import Mathlib.Data.Fintype.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

/-!
# Perfect elimination orderings and the Fulkerson–Gross theorem

An ordering of the vertices of a finite simple graph `G` is a bijection `σ : V ≃ Fin n`, with `w`
coming after `v` when `σ v < σ w`. It is a *perfect elimination ordering*
(`SimpleGraph.IsPerfectEliminationOrder`) when, for every vertex `v`, the neighbours of `v` that
come after `v` are pairwise adjacent; equivalently, every vertex `v` is simplicial in the subgraph
induced on `{w | σ v ≤ σ w}`.

The main result is the theorem of Fulkerson and Gross
(`SimpleGraph.isChordal_iff_exists_isPerfectEliminationOrder`): a finite graph is chordal if and
only if it admits a perfect elimination ordering.

* If `σ` is a perfect elimination ordering and `cycleGraph n` (`n ≥ 4`) embeds as an induced
  subgraph, the vertex of the cycle that comes first under `σ` has two distinct later neighbours on
  the cycle, which must be adjacent, giving a chord.
* Conversely, for a finite chordal graph, induction on `Nat.card V` selects a simplicial vertex `v`
  (`SimpleGraph.IsChordal.exists_isSimplicial`), places `v` first, and appends a perfect
  elimination ordering of the chordal subgraph induced on `{v}ᶜ`.

## Main definitions

* `SimpleGraph.IsPerfectEliminationOrder G σ`: for every vertex `v`, the neighbours of `v` that
  come after `v` under `σ` form a clique in `G`.

## Main results

* `SimpleGraph.isPerfectEliminationOrder_iff_forall_isSimplicial_induce`: `σ` is a perfect
  elimination ordering if and only if each vertex `v` is simplicial in `G.induce {w | σ v ≤ σ w}`.
* `SimpleGraph.IsPerfectEliminationOrder.isSimplicial_of_forall_adj_le`: a vertex that precedes
  all of its neighbours in a perfect elimination ordering (in particular, the first vertex) is
  simplicial.
* `SimpleGraph.IsPerfectEliminationOrder.of_embedding`,
  `SimpleGraph.Iso.isPerfectEliminationOrder_iff`: behaviour under order-preserving embeddings and
  graph isomorphisms.
* `SimpleGraph.IsPerfectEliminationOrder.isChordal`: every graph with a perfect elimination
  ordering is chordal.
* `SimpleGraph.IsChordal.exists_isPerfectEliminationOrder`: every finite chordal graph admits a
  perfect elimination ordering.
* `SimpleGraph.isChordal_iff_exists_isPerfectEliminationOrder`: **theorem of Fulkerson and Gross**,
  a finite graph is chordal if and only if it has a perfect elimination ordering.

## References

* D. R. Fulkerson and O. A. Gross, *Incidence matrices and interval graphs*, Pacific J. Math. 15
  (1965), 835–855.
* L. Vandenberghe and M. S. Andersen, *Chordal Graphs and Semidefinite Optimization*, Foundations
  and Trends in Optimization 1 (4), 2014, Section 4.1, Theorem 4.1.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {m n : ℕ} {σ : V ≃ Fin n}

/-- A bijection `σ : V ≃ Fin n` is a *perfect elimination ordering* of `G` when, for every vertex
`v`, the neighbours of `v` that come after `v` under `σ` are pairwise adjacent. -/
def IsPerfectEliminationOrder (G : SimpleGraph V) {n : ℕ} (σ : V ≃ Fin n) : Prop :=
  ∀ v, G.IsClique {w | G.Adj v w ∧ σ v < σ w}

theorem isPerfectEliminationOrder_def :
    G.IsPerfectEliminationOrder σ ↔ ∀ v, G.IsClique {w | G.Adj v w ∧ σ v < σ w} :=
  Iff.rfl

/-- A bijection `σ` is a perfect elimination ordering exactly when any two distinct later
neighbours of any vertex are adjacent. -/
theorem isPerfectEliminationOrder_iff :
    G.IsPerfectEliminationOrder σ ↔
      ∀ ⦃u v w⦄, G.Adj u v → G.Adj u w → σ u < σ v → σ u < σ w → v ≠ w → G.Adj v w := by
  simp only [isPerfectEliminationOrder_def, IsClique, Set.Pairwise, Set.mem_ofPred_eq, and_imp]
  exact ⟨fun h u v w huv huw hltv hltw hvw ↦ h u huv hltv huw hltw hvw,
    fun h u v huv hltv w huw hltw hvw ↦ h huv huw hltv hltw hvw⟩

/-- Two distinct neighbours of `u` that both come after `u` in a perfect elimination ordering are
adjacent. -/
theorem IsPerfectEliminationOrder.adj (hσ : G.IsPerfectEliminationOrder σ) {u v w : V}
    (hv : G.Adj u v) (hw : G.Adj u w) (huv : σ u < σ v) (huw : σ u < σ w) (hvw : v ≠ w) :
    G.Adj v w :=
  isPerfectEliminationOrder_iff.1 hσ hv hw huv huw hvw

/-- In a perfect elimination ordering, each vertex together with its later neighbours forms a
clique. -/
theorem IsPerfectEliminationOrder.isClique_insert (hσ : G.IsPerfectEliminationOrder σ) (v : V) :
    G.IsClique (insert v {w | G.Adj v w ∧ σ v < σ w}) := by
  simp +contextual [hσ v]

/-- An ordering `σ` is a perfect elimination ordering if and only if each vertex `v` is simplicial
in the subgraph induced on the vertices from `v` onward. -/
theorem isPerfectEliminationOrder_iff_forall_isSimplicial_induce :
    G.IsPerfectEliminationOrder σ ↔
      ∀ v, (G.induce {w | σ v ≤ σ w}).IsSimplicial ⟨v, Set.mem_ofPred.2 le_rfl⟩ := by
  refine ⟨fun hσ v ↦ isSimplicial_iff.2 fun ⟨x, hx⟩ hxv ⟨y, hy⟩ hyv hxy ↦ ?_,
    fun h ↦ isPerfectEliminationOrder_iff.2 fun u v w huv huw hltv hltw hvw ↦ ?_⟩
  · have hvx : G.Adj v x := induce_adj.1 hxv
    have hvy : G.Adj v y := induce_adj.1 hyv
    exact induce_adj.2 (hσ.adj hvx hvy
      (lt_of_le_of_ne (Set.mem_ofPred.1 hx) (σ.injective.ne hvx.ne))
      (lt_of_le_of_ne (Set.mem_ofPred.1 hy) (σ.injective.ne hvy.ne)) (Subtype.coe_ne_coe.2 hxy))
  · exact induce_adj.1 ((h u).adj (x := ⟨v, Set.mem_ofPred.2 hltv.le⟩)
      (y := ⟨w, Set.mem_ofPred.2 hltw.le⟩)
      (induce_adj.2 huv) (induce_adj.2 huw) (Subtype.coe_ne_coe.1 hvw))

/-- A vertex that precedes all of its neighbours in a perfect elimination ordering (in particular,
the first vertex) is simplicial. -/
theorem IsPerfectEliminationOrder.isSimplicial_of_forall_adj_le
    (hσ : G.IsPerfectEliminationOrder σ) {v : V} (hv : ∀ w, G.Adj v w → σ v ≤ σ w) :
    G.IsSimplicial v :=
  (isSimplicial_induce_iff (s := {w | σ v ≤ σ w}) (Set.mem_ofPred.2 le_rfl)
    (fun w hw ↦ Set.mem_ofPred.2 (hv w hw))).1
    (isPerfectEliminationOrder_iff_forall_isSimplicial_induce.1 hσ v)

/-- Every vertex ordering of a complete graph is a perfect elimination ordering. -/
@[simp]
theorem isPerfectEliminationOrder_top (σ : V ≃ Fin n) :
    (⊤ : SimpleGraph V).IsPerfectEliminationOrder σ :=
  fun _ ↦ IsClique.top _

/-- Perfect elimination orderings pull back along graph embeddings that preserve the relative order
of adjacent vertices. -/
theorem IsPerfectEliminationOrder.of_embedding {σ : V ≃ Fin m} {τ : W ≃ Fin n} (f : G ↪g H)
    (hmono : ∀ ⦃u v⦄, G.Adj u v → σ u < σ v → τ (f u) < τ (f v))
    (hτ : H.IsPerfectEliminationOrder τ) :
    G.IsPerfectEliminationOrder σ :=
  isPerfectEliminationOrder_iff.2 fun _ _ _ huv huw hltv hltw hvw ↦
    f.map_adj_iff.1 (hτ.adj (f.map_adj_iff.2 huv) (f.map_adj_iff.2 huw)
      (hmono huv hltv) (hmono huw hltw) (f.injective.ne hvw))

/-- Perfect elimination orderings are invariant under graph isomorphism. -/
theorem Iso.isPerfectEliminationOrder_iff (e : G ≃g H) (σ : W ≃ Fin n) :
    G.IsPerfectEliminationOrder (e.toEquiv.trans σ) ↔ H.IsPerfectEliminationOrder σ :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding (fun _ _ _ hlt ↦ by simpa using hlt),
    fun h ↦ h.of_embedding e.toEmbedding (fun _ _ _ hlt ↦ hlt)⟩

/-- Every graph admitting a perfect elimination ordering is chordal. -/
theorem IsPerfectEliminationOrder.isChordal (hσ : G.IsPerfectEliminationOrder σ) : G.IsChordal := by
  rw [isChordal_def]
  rintro k hk ⟨f⟩
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 4 := ⟨k - 4, by lia⟩
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_min_image Finset.univ (fun i : Fin (r + 4) ↦ σ (f i)) Finset.univ_nonempty
  have h01 : (cycleGraph (r + 4)).Adj i₀ (i₀ + 1) :=
    cycleGraph_adj.2 (.inr (add_sub_cancel_left i₀ 1))
  have h02 : (cycleGraph (r + 4)).Adj i₀ (i₀ - 1) :=
    cycleGraph_adj.2 (.inl (sub_sub_cancel i₀ 1))
  have hlt1 : σ (f i₀) < σ (f (i₀ + 1)) :=
    lt_of_le_of_ne (hi₀ _ (Finset.mem_univ _)) (σ.injective.ne (f.injective.ne h01.ne))
  have hlt2 : σ (f i₀) < σ (f (i₀ - 1)) :=
    lt_of_le_of_ne (hi₀ _ (Finset.mem_univ _)) (σ.injective.ne (f.injective.ne h02.ne))
  have hne : i₀ + 1 ≠ i₀ - 1 := fun h ↦ by
    have h2 : (1 : Fin (r + 4)) + 1 = 0 := by
      have := eq_sub_iff_add_eq.1 h
      have : i₀ + (1 + 1) = i₀ + 0 := by simpa [add_assoc] using this
      exact add_left_cancel this
    have hval := congrArg Fin.val h2
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < r + 4 by lia)] at hval
  have h12 : (cycleGraph (r + 4)).Adj (i₀ + 1) (i₀ - 1) :=
    f.map_adj_iff.1 (hσ.adj (f.map_adj_iff.2 h01) (f.map_adj_iff.2 h02) hlt1 hlt2
      (f.injective.ne hne))
  rcases cycleGraph_adj.1 h12 with h | h
  · have := sub_eq_iff_eq_add.1 h
    simp at this
  · have h3 : (1 : Fin (r + 4)) + 1 + 1 = 0 := by
      have := eq_add_of_sub_eq (sub_eq_iff_eq_add.1 h)
      have : i₀ + 0 = i₀ + (1 + 1 + 1) := by
        simpa [add_comm, add_left_comm, add_assoc] using this
      exact (add_left_cancel this).symm
    have hval := congrArg Fin.val h3
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < r + 4 by lia),
      Nat.mod_eq_of_lt (show 3 < r + 4 by lia)] at hval

/-- Prepending a simplicial vertex `v` to a perfect elimination ordering of `G − v` gives a
perfect elimination ordering of `G`. -/
private theorem exists_isPerfectEliminationOrder_of_isSimplicial {v : V} (hv : G.IsSimplicial v)
    {τ : {w // w ≠ v} ≃ Fin n} (hτ : (G.induce {v}ᶜ).IsPerfectEliminationOrder τ) :
    ∃ σ : V ≃ Fin (n + 1), G.IsPerfectEliminationOrder σ := by
  classical
  let σ : V ≃ Fin (n + 1) :=
    ((Equiv.optionSubtypeNe v).symm.trans (Equiv.optionCongr τ)).trans (finSuccEquiv n).symm
  have hσv : σ v = 0 := by simp [σ]
  have hσne {w : V} (hw : w ≠ v) : σ w = (τ ⟨w, hw⟩).succ := by simp [σ, hw]
  refine ⟨σ, isPerfectEliminationOrder_iff.2 fun u x y hux huy hltx hlty hxy ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    exact hv.adj hux huy hxy
  · have hx : x ≠ v := fun hx ↦ by subst hx; simp [hσv] at hltx
    have hy : y ≠ v := fun hy ↦ by subst hy; simp [hσv] at hlty
    rw [hσne huv, hσne hx, Fin.succ_lt_succ_iff] at hltx
    rw [hσne huv, hσne hy, Fin.succ_lt_succ_iff] at hlty
    exact induce_adj.1 (hτ.adj (u := ⟨u, huv⟩) (v := ⟨x, hx⟩) (w := ⟨y, hy⟩)
      (induce_adj.2 hux) (induce_adj.2 huy) hltx hlty (Subtype.coe_ne_coe.1 hxy))

/-- Every finite chordal graph admits a perfect elimination ordering. -/
theorem IsChordal.exists_isPerfectEliminationOrder [Finite V] (hG : G.IsChordal) :
    ∃ σ : V ≃ Fin (Nat.card V), G.IsPerfectEliminationOrder σ := by
  induction hn : Nat.card V generalizing V with
  | zero =>
    have : IsEmpty V := Finite.card_eq_zero_iff.1 hn
    exact ⟨Equiv.equivOfIsEmpty V (Fin 0), fun v ↦ isEmptyElim v⟩
  | succ n ih =>
    classical
    have : Nonempty V := (Nat.card_pos_iff.1 (by lia)).1
    obtain ⟨v, hv⟩ := hG.exists_isSimplicial
    have hcard : Nat.card {w // w ≠ v} = n := by
      have h := Nat.card_congr (Equiv.optionSubtypeNe v)
      rw [Finite.card_option, hn] at h
      exact Nat.succ.inj h
    obtain ⟨τ, hτ⟩ := ih (G := G.induce {v}ᶜ) (hG.induce {v}ᶜ) hcard
    exact exists_isPerfectEliminationOrder_of_isSimplicial hv hτ

/-- **Theorem of Fulkerson and Gross.** A finite graph is chordal if and only if it has a perfect
elimination ordering. -/
theorem isChordal_iff_exists_isPerfectEliminationOrder [Finite V] :
    G.IsChordal ↔ ∃ (n : ℕ) (σ : V ≃ Fin n), G.IsPerfectEliminationOrder σ :=
  ⟨fun hG ↦ let ⟨σ, hσ⟩ := hG.exists_isPerfectEliminationOrder; ⟨_, σ, hσ⟩,
    fun ⟨_, _, hσ⟩ ↦ hσ.isChordal⟩

end SimpleGraph
