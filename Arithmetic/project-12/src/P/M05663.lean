module

public import P.M67548

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w194274
open w903466 v767560 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ}

def w692119 (nd : Fin k ↪ OnePoint K) (N : Finset (OnePoint K)) : Prop := ∀ v, v ∈ N ↔ v ∈ Set.range nd

def v842903 (N : Finset (OnePoint K)) : Fin N.card ↪ OnePoint K := N.equivFin.symm.toEmbedding.trans (.subtype _)

omit [Field K] in
theorem w495002 (N : Finset (OnePoint K)) : w692119 (v842903 N) N := fun v =>
  ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp [v842903]⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
theorem w692119.v509008 (h : w692119 nd N) (i : Fin k) : nd i ∈ N := (h _).2 ⟨i, rfl⟩

theorem w692119.v017624 (h : w692119 nd N) (F : OnePoint K → ℝ) : ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  have : N = Finset.univ.map nd := Finset.ext fun v => by simpa using h v
  rw [this, Finset.sum_map]

theorem w692119.v513559 [DecidableEq (OnePoint K)] (h : w692119 nd N) (r : OnePoint K ↪ OnePoint K) :
    w692119 (nd.trans r) (N.image r) := fun v => by
  simp only [Finset.mem_image, h _, Set.mem_range, exists_exists_eq_and, Function.Embedding.trans_apply]

theorem w692119.w513030 {k' : ℕ} {w258507 : Fin k' ↪ OnePoint K} {N' : Finset (OnePoint K)} (h : w692119 nd N)
    (h' : w692119 w258507 N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, w258507 (e v) = nd v) ∧
      ∀ w ∉ Set.range e, w258507 w ∉ N := by
  choose e he using fun v => (h' _).1 (sub (h.v509008 v))
  refine ⟨⟨e, fun v w hvw => nd.injective (by rw [← he, ← he, hvw])⟩, he, fun w hw hN => ?_⟩
  obtain ⟨v, w573381⟩ := (h _).1 hN
  exact hw ⟨v, w258507.injective ((he v).trans w573381)⟩
end Sets

variable [Infinite K] (h : w692119 nd N) (z : OnePoint K → w559729 M) (s : OnePoint K)
include h

theorem w692119.w009761 (R : ℕ) : w674138 N z R s = w482941 nd (fun v => z (nd v)) R s := by
  obtain ⟨e, he, w069986⟩ := h.w513030 (w495002 N) subset_rfl
  exact w911933 (w258507 := v842903 N) (y' := fun v => z (v842903 N v)) _ _ _ _ e he (fun v => by rw [he])
    fun w hw => (w069986 w hw ((w495002 N).v509008 w)).elim

theorem w692119.w329987 (Λ : w143928 K) : w397415 Λ N z s = w560285 Λ nd (fun v => z (nd v)) s := funext fun f => by
  classical
  have := (h.v513559 (w444921 Λ f)).w009761 (fun v => Λ.Q f • z (Λ.up f v)) (Λ.v485831 f s) (f * Λ.q ^ f)
  simp only [Function.Embedding.trans_apply, w444921, Function.Embedding.coeFn_mk, Λ.w463702] at this
  exact congrArg ((Λ.Q f)⁻¹ • ·) this

theorem w692119.w133974 (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    w926984 p N z s = w156399 p nd (fun v => z (nd v)) s := by
  rw [w926984, h.w329987, w156399]

end w357961.w080701.w194274
