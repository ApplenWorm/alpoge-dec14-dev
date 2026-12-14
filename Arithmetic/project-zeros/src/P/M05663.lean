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
  ⟨fun w573381 => ⟨N.equivFin ⟨v, w573381⟩, by simp [v842903]⟩, fun ⟨i, hi⟩ => hi ▸ (N.equivFin.symm i).2⟩

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
theorem w692119.v509008 (h : w692119 nd N) (i : Fin k) : nd i ∈ N := (h _).2 ⟨i, rfl⟩

theorem w692119.v017624 (h : w692119 nd N) (F : OnePoint K → ℝ) : ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  rw [show N = Finset.univ.map nd from Finset.ext fun v => by simp [h v], Finset.sum_map]

theorem w692119.v513559 [DecidableEq (OnePoint K)] (h : w692119 nd N) (r : OnePoint K ↪ OnePoint K) :
    w692119 (nd.trans r) (N.image r) := by
  intro v
  simp [h _]

theorem w692119.w513030 {k' : ℕ} {w258507 : Fin k' ↪ OnePoint K} {N' : Finset (OnePoint K)} (h : w692119 nd N)
    (h' : w692119 w258507 N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, w258507 (e v) = nd v) ∧
      ∀ w ∉ Set.range e, w258507 w ∉ N := by
  have hx : ∀ v, ∃ w, w258507 w = nd v := fun v => (h' (nd v)).1 (sub (h.v509008 v))
  choose f hf using hx
  refine ⟨⟨f, fun a b hab => nd.injective (by rw [← hf a, ← hf b, hab])⟩, hf, ?_⟩
  intro w hw hN
  obtain ⟨i, hi⟩ := (h _).1 hN
  exact hw ⟨i, w258507.injective ((hf i).trans hi)⟩
end Sets

variable [Infinite K] (h : w692119 nd N) (z : OnePoint K → w559729 M) (s : OnePoint K)
include h

theorem w692119.w009761 (R : ℕ) : w674138 N z R s = w482941 nd (fun v => z (nd v)) R s := by
  obtain ⟨e, he, hout⟩ := h.w513030 (w495002 N) subset_rfl
  refine (w728175 (v842903 N) (fun v => z (v842903 N v)) R s (w272594 N z R)
    (fun v => w032860 (v842903 N) (fun v => z (v842903 N v)) R v) fun _ => rfl).trans ?_
  refine w911933 nd _ R s e he (fun v => by simp only [he]) fun w hw => ?_
  exact absurd ((w495002 N).v509008 w) (hout w hw)

theorem w692119.w329987 (Λ : w143928 K) : w397415 Λ N z s = w560285 Λ nd (fun v => z (nd v)) s := by
  classical
  funext f
  have key := (h.v513559 (w444921 Λ f)).w009761 (fun v => Λ.Q f • z (Λ.up f v)) (Λ.v485831 f s) (f * Λ.q ^ f)
  refine congrArg (fun x => (Λ.Q f)⁻¹ • x) (key.trans (congrArg
    (fun y => w482941 (nd.trans (w444921 Λ f)) y (f * Λ.q ^ f) (Λ.v485831 f s)) (funext fun v => ?_)))
  show Λ.Q f • z (Λ.up f (Λ.v485831 f (nd v))) = Λ.Q f • z (nd v)
  rw [Λ.w463702]

theorem w692119.w133974 (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    w926984 p N z s = w156399 p nd (fun v => z (nd v)) s := by
  unfold w926984 w156399
  rw [h.w329987 z s]

end w357961.w080701.w194274
