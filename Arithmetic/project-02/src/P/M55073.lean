import P.M45104
import P.M03148

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w494574.w570755
open w541206 (w569116)
open w742786 (v294300 w486150 shift)

private theorem w591764 (pl : w953830) {R : Type} [CommRing R] {g : ℕ} {C : w569116 R g} (hC : C.v225906)
    {p : ℕ → R} (hp : w884527 C p) (k : ℕ) (a : Fin k → R) :
    v080867 p (shift C k a) = p k + ∑ j, a j * p j := by
  obtain ⟨⟨χ, hχ⟩, hf, -⟩ := (pl R g C hC).2 p hp
  have mem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hs : shift C k a = ((⟨C.f k, mem k⟩ + ∑ j, a j • ⟨C.f j, mem j⟩ : C.ring) : R⸨X⸩) := by
    rw [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum]
    simp only [w742786.v419449, shift]
  rw [hs, ← hχ, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp only [hχ, hf]

private theorem w968479 {A : Type} [CommRing A] [Algebra ℂ A] {k d : ℕ} (u : w209440 k d) (φ f : A)
    (χ : A →ₐ[ℂ] ℂ) (h : v294300 u.1 φ f = 0) : (u.F (χ φ)).IsRoot (χ f) := by
  have h' := congrArg χ h
  simp only [v294300, map_add, map_sub, map_sum, map_smul, map_mul, map_pow, map_zero, smul_eq_mul] at h'
  simp only [w209440.F, IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul, mul_assoc]
  exact h'

theorem w167213 : w861900 := by
  intro e w785716 g n k d P S G M a a' hk hg hd hM w023342 ha ha'
  classical
  let C : P → w569116 ℂ g := fun p => (M p).tow569116
  obtain ⟨w, hw₁, hw₂, w669210, hw⟩ := e.w551642 g k d P S G C a a' hk hg hd (fun p => ⟨(hM p).1.1, (hM p).2⟩)
    (fun j l => w023342 (Sum.inl (j, l))) ha ha'
  let T : Fin n → P → ℂ := fun i p => v080867 ((M p).val i) (shift (C p) k (a p))
  let Y : Fin n → P → ℂ := fun i p => v080867 ((M p).val i) (shift (C p) (k + 1) (a' p))
  have w107972 : ∀ i l, (fun p => (M p).val i l) ∈ S := fun i l => w023342 (Sum.inr (i, l))
  have hT : ∀ i, T i ∈ S := fun i => by
    have : T i = fun p => (M p).val i k + ∑ j, a p j * (M p).val i j := funext fun p =>
      w591764 e.points (hM p).1.1 ((hM p).1.2 i) k (a p)
    rw [this]
    have hs : (∑ j : Fin k, (fun p => a p j) * fun p => (M p).val i j) ∈ S :=
      S.sum_mem fun j _ => S.mul_mem (ha j) (w107972 i j)
    convert S.add_mem (w107972 i k) hs using 1
    funext p
    simp [Finset.sum_apply]
  have hY : ∀ i, Y i ∈ S := fun i => by
    have : Y i = fun p => (M p).val i (k + 1) + ∑ j, a' p j * (M p).val i j := funext fun p =>
      w591764 e.points (hM p).1.1 ((hM p).1.2 i) (k + 1) (a' p)
    rw [this]
    have hs : (∑ j : Fin (k + 1), (fun p => a' p j) * fun p => (M p).val i j) ∈ S :=
      S.sum_mem fun j _ => S.mul_mem (ha' j) (w107972 i j)
    convert S.add_mem (w107972 i (k + 1)) hs using 1
    funext p
    simp [Finset.sum_apply]
  let u : P → w490443 k d n := fun p => (w p, fun i => (T i p, Y i p))
  let ev : P → S →+* ℂ := fun p => (Pi.evalRingHom (fun _ : P => ℂ) p).comp S.val.toRingHom
  obtain ⟨Θ, hΘ⟩ := w785716 k hk
  let τ : Fin n → S := fun i => MvPolynomial.aeval
    (fun o : Option (v167553 k) => o.elim (⟨T i, hT i⟩ : S) fun q => (⟨fun p => (w p).1 q, hw₁ q⟩ : S)) Θ
  have hτ : ∀ i p, (τ i).1 p = MvPolynomial.aeval (fun o : Option (v167553 k) => o.elim (T i p) (w p).1) Θ := by
    intro i p
    change ev p (τ i) = _
    dsimp only [τ]
    rw [MvPolynomial.map_aeval, MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
    congr 1
    funext o
    cases o <;> rfl
  let θ : S := ⟨_, w669210⟩ * ((∏ i, τ i) * ∏ q ∈ Finset.univ.offDiag, ((⟨T q.1, hT q.1⟩ : S) - ⟨T q.2, hT q.2⟩))
  have hθ : ∀ p, θ.1 p = (v730958 (w p).2).discr * ((∏ i, (τ i).1 p) * ∏ q ∈ Finset.univ.offDiag, (T q.1 p - T q.2 p)) := by
    intro p
    change ev p θ = _
    simp only [θ, map_mul, map_prod, map_sub]
    rfl
  refine ⟨u, θ, τ, hw₁, hw₂, fun i => ⟨hT i, hY i⟩, fun p => ?_⟩
  have w222260 : (C p).v225906 := (hM p).1.1
  obtain ⟨φ, hφ, -⟩ := e.w357698.w083346 w222260 hg (a p)
  obtain ⟨f, hf, -⟩ := e.w357698.w083346 w222260 (hg.trans k.le_succ) (a' p)
  have w618899 : w486150 φ f (w p) := (hw p φ f hφ hf (w p)).2 rfl
  have w432456 : ∀ i, ((w p).F (T i p)).IsRoot (Y i p) := fun i => by
    obtain ⟨⟨χ, hχ⟩, -⟩ := (e.points ℂ g (C p) w222260).2 _ ((hM p).1.2 i)
    have h := w968479 (w p) φ f χ w618899.2.2.1
    rwa [hχ, hχ, hφ, hf] at h
  have w926297 : (w p).w767388 ↔ (v730958 (w p).2).Separable :=
    ⟨fun h => h.2, (e.w173104 (C p).ring g k d φ f (w p) (e.w340082.1 g (C p) w222260) hk w618899).2.1⟩
  have hsep : ∀ i, (τ i).1 p ≠ 0 ↔ ((w p).F (T i p)).Separable := fun i => by
    rw [hτ]
    exact hΘ d (w p) (T i p)
  refine ⟨fun v => ⟨fun w573381 => ?_, fun w573381 => ?_⟩, ?_, fun i => ⟨w432456 i, hsep i⟩⟩
  · obtain ⟨hv₁, hv₂⟩ := w573381
    refine Prod.ext ((hw p φ f hφ hf v.1).1 (hv₁ φ f hφ hf)) (funext fun i => ?_)
    exact hv₂ i
  · subst w573381
    exact ⟨fun φ' f' hφ' hf' => (hw p φ' f' hφ' hf' (w p)).2 rfl, fun i => rfl⟩
  · rw [hθ, mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff,
      ← w742786.w699099, ← w926297]
    simp only [w490443.w767388, u, w209440.w482450, Set.mem_univ, true_and, Finset.mem_univ, forall_const,
      Finset.mem_offDiag, sub_ne_zero, hsep]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, fun i => ⟨h₂ i, w432456 i⟩, fun i j hij => by_contra fun h => h₃ (i, j) h hij⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, fun i => (h₂ i).1, fun q hq h => hq (h₃ h)⟩

end w439130.w705092.w494574.w570755
