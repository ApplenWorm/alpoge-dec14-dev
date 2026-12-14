import P.M63191
import P.M32929

set_option autoImplicit false
noncomputable section
namespace w581521.v169275.w509195
open Matrix Complex w581521.L

section
variable {ι : Type} {n : ℕ} (e : Module.Basis ι ℂ (w295602 n ℂ)) {A : w427199 n ℂ} {d : ι → ℂ} {w : w295602 n ℂ} {μ : ℂ} {j k : ι}
theorem w648953 (h : ∀ i, A *ᵥ e i = d i • e i) (w : w295602 n ℂ) (k : ι) : e.repr (A *ᵥ w) k = d k * e.repr w k :=
  LinearMap.congr_fun (e.ext (f₁ := e.coord k ∘ₗ A.mulVecLin) (f₂ := d k • e.coord k) fun i => by
    classical
    simp only [LinearMap.comp_apply, mulVecLin_apply, h, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with q <;> simp [q]) w
theorem w100299 (h : ∀ i, A *ᵥ e i = d i • e i) (q : A *ᵥ w = μ • w) (n : d k ≠ μ) : e.repr w k = 0 := by
  have := w648953 e h w k
  rw [q, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left n.symm
theorem v122109 (h : ∀ k, k ≠ j → e.repr w k = 0) : w = e.repr w j • e j := e.repr.injective (Finsupp.ext fun k => by
  classical
  rw [map_smul, Finsupp.smul_apply, e.repr_self, Finsupp.single_apply]
  split_ifs with q
  · simp [q]
  · simp [h k (Ne.symm q)])
theorem w231635 {B : w427199 n ℂ} (h : ∀ i, A *ᵥ e i = B *ᵥ e i) : A = B :=
  ext_iff_mulVec.2 (LinearMap.congr_fun (e.ext (f₁ := A.mulVecLin) (f₂ := B.mulVecLin) h))
end

variable {D : w063846} {r : ℕ} {e : Module.Basis (Fin r × Fin 3) ℂ (w295602 D.n ℂ)} {σ τ : Fin r} {w : w295602 D.n ℂ}
def wt (σ : Fin r) (i : Fin r × Fin 3) : ℂ := if σ = i.1 then 1 - (i.2.1 : ℂ) else 0
theorem w987732 (σ : Fin r) (a : Fin 3) : wt σ (σ, a) = 1 - (a.1 : ℂ) := if_pos rfl
theorem w842738 {i : Fin r × Fin 3} (h : σ ≠ i.1) : wt σ i = 0 := if_neg h
theorem nz {a : Fin 3} (n : a ≠ 1) : 1 - (a.1 : ℂ) ≠ 0 := fun z => n (Fin.ext (Nat.cast_eq_one.1 (sub_eq_zero.1 z).symm))
def w059037 (c : ℂ) (p q : Fin 3 → ℂ) : Fin 3 → ℂ := ![p 1 * q 0 - p 0 * q 1, c * (p 0 * q 2 - p 2 * q 0), p 2 * q 1 - p 1 * q 2]
variable (e) in
def w569026 : Prop := ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = wt σ i • e i
variable (e) in
def v821038 (σ : Fin r) (p : Fin 3 → ℂ) : w295602 D.n ℂ := p 0 • e (σ, 0) + p 1 • e (σ, 1) + p 2 • e (σ, 2)
theorem w882243 (x : w295602 D.n ℂ) : ∃ p : Fin r → Fin 3 → ℂ, x = ∑ σ, v821038 e σ (p σ) := ⟨fun σ a => e.repr x (σ, a),
  (e.sum_repr x).symm.trans ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun _ _ => Fin.sum_univ_three _))⟩
variable (h : w569026 e)
include h
theorem w916589 (σ i j) : ad D.L ℂ (e (σ, 1)) *ᵥ ad D.L ℂ (e i) *ᵥ e j = (wt σ i + wt σ j) • ad D.L ℂ (e i) *ᵥ e j := by
  have := congrArg (· *ᵥ e j) (w343292 (L := D.L) (e (σ, 1)) (e i))
  simp only [h σ, w758509, smul_mulVec, sub_mulVec, ← mulVec_mulVec, mulVec_smul] at this
  rw [add_smul]
  exact (eq_sub_iff_add_eq.1 this).symm
theorem w583709 (n : σ ≠ τ) (a b : Fin 3) : ad D.L ℂ (e (σ, a)) *ᵥ e (τ, b) = 0 := by
  rcases eq_or_ne a 1 with rfl | p
  · rw [h, w842738 n, zero_smul]
  rcases eq_or_ne b 1 with rfl | q
  · rw [w605519, h, w842738 n.symm, zero_smul, neg_zero]
  refine e.forall_coord_eq_zero_iff.1 fun k => ?_
  rcases eq_or_ne σ k.1 with rfl | s
  · exact w100299 e (h τ) (w916589 h τ _ _) (by rw [w842738 n.symm, w842738 (i := (k.1, a)) n.symm, w987732, zero_add]; exact (nz q).symm)
  · exact w100299 e (h σ) (w916589 h σ _ _) (by rw [w842738 s, w842738 (i := (τ, b)) n, w987732, add_zero]; exact (nz p).symm)
theorem tor (z : ∀ σ, ad D.L ℂ (e (σ, 1)) *ᵥ w = 0) : (∀ k : _ × _, k.2 ≠ 1 → e.repr w k = 0) ∧
    ∀ σ a, ad D.L ℂ w *ᵥ e (σ, a) = (e.repr w (σ, 1) * (1 - (a.1 : ℂ))) • e (σ, a) := by
  have a : ∀ k : _ × _, k.2 ≠ 1 → e.repr w k = 0 := fun k n =>
    w100299 e (h k.1) ((z _).trans (zero_smul ℂ w).symm) ((w987732 k.1 k.2).trans_ne (nz n))
  refine ⟨a, fun σ b => ?_⟩
  conv_lhs => rw [← e.sum_repr w, w963047, sum_mulVec]
  rw [Finset.sum_eq_single (σ, 1) (fun k _ n => ?_) (by simp), w758509, smul_mulVec, h, w987732, smul_smul]
  rw [w758509, smul_mulVec]
  rcases eq_or_ne k.2 1 with q | q
  · exact smul_eq_zero_of_right _ (w583709 h (fun s => n (Prod.ext s q)) k.2 b)
  · exact smul_eq_zero_of_left (a k q) _
theorem w192910 (z : ∀ σ, ad D.L ℂ (e (σ, 1)) *ᵥ w = 0) (q : ∀ τ, σ ≠ τ → ad D.L ℂ w *ᵥ e (τ, 0) = 0) :
    w = e.repr w (σ, 1) • e (σ, 1) := v122109 e fun ⟨τ, a⟩ n => by
  rcases eq_or_ne a 1 with rfl | p
  · simpa [e.ne_zero] using ((tor h z).2 τ 0).symm.trans (q τ fun s => n (by rw [s]))
  · exact (tor h z).1 _ p
theorem w017494 : ∃ c : Fin r → ℂ, ∀ p q : Fin r → Fin 3 → ℂ,
    ad D.L ℂ (∑ σ, v821038 e σ (p σ)) *ᵥ ∑ σ, v821038 e σ (q σ) = ∑ σ, v821038 e σ (w059037 (c σ) (p σ) (q σ)) := by
  choose c hc using fun σ => (⟨_, w192910 h (fun τ => by
      rw [w916589 h]
      rcases eq_or_ne τ σ with rfl | n
      · rw [w987732, w987732]; norm_num
      · rw [w842738 n, w842738 n, add_zero, zero_smul]) fun τ n => by
      rw [w343292, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w583709 h n, w583709 h n, mulVec_zero, mulVec_zero, sub_zero]⟩ :
    ∃ c : ℂ, ad D.L ℂ (e (σ, 0)) *ᵥ e (σ, 2) = c • e (σ, 1))
  refine ⟨c, fun p q => ?_⟩
  rw [w963047, sum_mulVec]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have a : ad D.L ℂ (e (σ, 1)) *ᵥ e (σ, 0) = e (σ, 0) := by rw [h, w987732]; simp
  have b : ad D.L ℂ (e (σ, 1)) *ᵥ e (σ, 2) = -e (σ, 2) := by rw [h, w987732]; norm_num
  rw [mulVec_sum, Finset.sum_eq_single σ (fun τ _ n => by
    simp only [v821038, w512220, w758509, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, w583709 h n.symm, smul_zero, add_zero]) (by simp)]
  simp only [v821038, w512220, w758509, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, w567354, a, b, hc, w059037, cons_val,
    w605519 (e (σ, 0)) (e (σ, 1)), w605519 (e (σ, 2)) (e (σ, 1)), w605519 (e (σ, 2)) (e (σ, 0))]
  module
theorem w463762 (x u v : w295602 D.n ℂ) : ad D.L ℂ x *ᵥ ad D.L ℂ (ad D.L ℂ x *ᵥ u) *ᵥ ad D.L ℂ x *ᵥ v = 0 := by
  obtain ⟨c, hc⟩ := w017494 h
  obtain ⟨x, rfl⟩ := w882243 (e := e) x
  obtain ⟨u, rfl⟩ := w882243 (e := e) u
  obtain ⟨v, rfl⟩ := w882243 (e := e) v
  rw [hc, hc, hc, hc]
  exact Finset.sum_eq_zero fun σ _ => by simp only [v821038, w059037, cons_val]; module
theorem w298454 (a : Fin r → ℂ) : ∃ Ω : w427199 D.n ℂ, (∀ x, Ω * ad D.L ℂ x = ad D.L ℂ x * Ω) ∧ ∀ i, Ω *ᵥ e i = a i.1 • e i := by
  obtain ⟨c, hc⟩ := w017494 h
  obtain ⟨Ω, q⟩ : ∃ Ω : w427199 D.n ℂ, ∀ i, Ω *ᵥ e i = a i.1 • e i := ⟨LinearMap.toMatrix' (e.constr ℂ fun i => a i.1 • e i),
    fun i => (LinearMap.toMatrix'_mulVec _ _).trans (e.constr_basis ℂ _ i)⟩
  have s : ∀ p : Fin r → Fin 3 → ℂ, Ω *ᵥ ∑ σ, v821038 e σ (p σ) = ∑ σ, v821038 e σ (a σ • p σ) := fun p => by
    simp only [mulVec_sum, v821038, mulVec_add, mulVec_smul, q, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨Ω, fun x => ext_iff_mulVec.2 fun y => ?_, q⟩
  obtain ⟨x, rfl⟩ := w882243 (e := e) x
  obtain ⟨y, rfl⟩ := w882243 (e := e) y
  rw [← mulVec_mulVec, ← mulVec_mulVec, hc, s, s, hc]
  exact Finset.sum_congr rfl fun σ _ => by simp only [v821038, w059037, cons_val, Pi.smul_apply, smul_eq_mul]; module
theorem w764902 {Ω : w427199 D.n ℂ} (c : ∀ x, Ω * ad D.L ℂ x = ad D.L ℂ x * Ω) (i : Fin r × Fin 3) :
    Ω *ᵥ e i = e.repr (Ω *ᵥ e (i.1, 1)) (i.1, 1) • e i := by
  obtain ⟨σ, a⟩ := i
  have k : ∀ x y, ad D.L ℂ (Ω *ᵥ x) *ᵥ y = Ω *ᵥ ad D.L ℂ x *ᵥ y := fun x y => by
    rw [w605519, mulVec_mulVec, ← c, ← mulVec_mulVec, w605519 x, mulVec_neg]
  have z : ∀ τ, ad D.L ℂ (e (τ, 1)) *ᵥ Ω *ᵥ e (σ, 1) = 0 := fun τ => by
    rw [w605519, k, h]; simp [wt]
  rcases eq_or_ne a 1 with rfl | n
  · exact w192910 h z fun τ q => by rw [k, w583709 h q, mulVec_zero]
  have := (tor h z).2 σ a
  rw [k, h, w987732, mulVec_smul, mul_comm, mul_smul] at this
  exact smul_right_injective _ (nz n) this
theorem w257273 {g : w427199 D.n ℂ} (a : w954675 D.L g) (f : ∀ σ, g *ᵥ e (σ, 1) = e (σ, 1)) (i : Fin r × Fin 3) : ∃ l : ℂ, g *ᵥ e i = l • e i := by
  obtain ⟨σ, b⟩ := i
  rcases eq_or_ne b 1 with rfl | n
  · exact ⟨1, (f σ).trans (one_smul _ _).symm⟩
  refine ⟨_, v122109 e fun ⟨τ, c⟩ q => w100299 e (h σ) (μ := 1 - (b.1 : ℂ)) (by rw [← f σ, ← a.w059037, h, w987732, mulVec_smul]) ?_⟩
  rcases eq_or_ne σ τ with rfl | s
  · exact fun z => q (Prod.ext rfl (Fin.ext (Nat.cast_injective (sub_right_injective ((w987732 _ _).symm.trans z)))))
  · exact (w842738 s).trans_ne (nz n).symm

end w581521.v169275.w509195
