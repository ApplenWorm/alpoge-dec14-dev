import P.M57869

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w175273.w205455
open Matrix Complex w581521 w581521.L w175273.S w175273.w129794
open w810138 (w613553 v460876 w300491 w238469 w499241 w040329 v804937 w805591 w073643)
open w810138.w468798 (w074208 sym)
open w228282 (v602622 w601501 w819929 w907858 w781981 v708981 v918804 w340883 w833695 w982834 w772616 w599178 w694113)
variable {n : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {χ χ' : w295602 n ℚ} {φ φ' : w295602 n ℂ → ℂ}
abbrev v115716 (D : w194980 n) (μ₀ : w295602 n ℂ) (a : {a // w323984 D μ₀ a}) : ℝ := ∑ i, ∑ j, |a.1 i j|
structure w161820 (D : w194980 n) (μ₀ : w295602 n ℂ) (χ : w295602 n ℚ) (φ : w295602 n ℂ → ℂ) : Prop where
  ho : ∃ f : w196953 D μ₀ → ℂ, ∀ μ F, w012146 D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ
  w942977 : ∀ μ ∈ v202846 D μ₀, (fun a => φ (v708981 a.1⁻¹ *ᵥ μ)) ∈ w497977 (v115716 D μ₀)
  w899098 : ∀ s ∈ G D ℂ 2, ∀ μ ∈ v202846 D μ₀, φ ((1 + ad D.L ℂ (-s)) *ᵥ μ) = w228282.w221971 (v508012 ℂ χ ⬝ᵥ s) * φ μ
theorem w183066 (s : w295602 n ℂ) : w228282.w221971 (v508012 ℂ 0 ⬝ᵥ s) = 1 := by simp [w228282.w221971, v508012, dotProduct]
theorem w161820.c (c : ℂ) : w161820 D μ₀ 0 fun _ => c :=
  ⟨⟨fun _ => c, fun _ _ _ => ⟨analyticAt_const, rfl⟩⟩, fun _ _ => (w497977 _).algebraMap_mem c, fun _ _ _ _ => by rw [w183066, one_mul]⟩
theorem w161820.mul (h : w161820 D μ₀ χ φ) (h' : w161820 D μ₀ χ' φ') : w161820 D μ₀ (χ + χ') fun μ => φ μ * φ' μ :=
  ⟨h.ho.elim fun f p => h'.ho.elim fun f' q => ⟨f * f', fun μ F m => ⟨(p μ F m).1.mul (q μ F m).1,
    congrArg₂ (· * ·) (p μ F m).2 (q μ F m).2⟩⟩,
    fun μ m => mul_mem (h.w942977 μ m) (h'.w942977 μ m), fun s a μ m => by
      rw [h.w899098 s a μ m, h'.w899098 s a μ m, show v508012 ℂ (χ + χ') = v508012 ℂ χ + v508012 ℂ χ' from funext fun _ => Rat.cast_add _ _, add_dotProduct,
        w228282.w221971, w228282.w221971, w228282.w221971, mul_add, Complex.exp_add, mul_mul_mul_comm]⟩
theorem w161820.v078602 {ι : Type} (t : Finset ι) {φ : ι → w295602 n ℂ → ℂ} (h : ∀ i ∈ t, w161820 D μ₀ χ (φ i)) : w161820 D μ₀ χ fun μ => ∑ i ∈ t, φ i μ :=
  Finset.sum_fn t φ ▸ Finset.sum_induction φ (w161820 D μ₀ χ) (fun _ _ h h' => ⟨h.ho.elim fun f p => h'.ho.elim fun f' q =>
    ⟨f + f', fun μ F m => ⟨(p μ F m).1.add (q μ F m).1, congrArg₂ (· + ·) (p μ F m).2 (q μ F m).2⟩⟩, fun μ m => add_mem (h.w942977 μ m) (h'.w942977 μ m),
      fun s a μ m => by rw [Pi.add_apply, h.w899098 s a μ m, h'.w899098 s a μ m, Pi.add_apply, mul_add]⟩)
    ⟨(w161820.c 0).ho, (w161820.c 0).w942977, fun _ _ _ _ => (mul_zero _).symm⟩ h
theorem w161820.v454453 {ι : Type} {χ : ι → w295602 n ℚ} {φ : ι → w295602 n ℂ → ℂ} (h : ∀ i, w161820 D μ₀ (χ i) (φ i)) (β : ι → ℕ) (t : Finset ι) :
    w161820 D μ₀ (∑ i ∈ t, β i • χ i) fun μ => ∏ i ∈ t, φ i μ ^ β i := by
  induction t using Finset.cons_induction with
  | empty => exact .c 1
  | cons i t _ ih =>
    simp only [Finset.sum_cons, Finset.prod_cons]
    refine .mul ?_ ih
    induction β i with
    | zero => simpa using w161820.c 1
    | succ k w919495 => simpa only [pow_succ, succ_nsmul] using w919495.mul (h i)
variable (w109143 : w781405) (h₀ : μ₀ ∈ w715738 D)
include w109143 h₀
theorem w448328 (a : {a // w323984 D μ₀ a}) {μ} (m : μ ∈ v202846 D μ₀) : v708981 a.1⁻¹ *ᵥ μ ∈ v202846 D μ₀ :=
  ((w109143 n D μ₀ h₀).1 _ _ a.2 a.2).2.2.2.2.le ⟨μ, m, rfl⟩
theorem w161820.v144078 (h : w161820 D μ₀ χ φ) : ∃ f, w951978 D μ₀ 0 χ f ∧ ∀ μ F, w012146 D μ₀ μ F → f F = φ μ := by
  obtain ⟨f, p⟩ := h.ho
  refine ⟨f, ⟨fun F ⟨μ, m⟩ => (p μ F m).1.analyticWithinAt, fun μ F m u d => ?_, fun s a μ F m => ?_, fun μ F m => ?_⟩, fun μ F m => (p μ F m).2⟩
  · rw [pow_zero, mul_one, (p μ F m).2]
    refine (p μ (of F * u :) ⟨m.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) d.isUnit).trans m.2.2⟩).2
    change _ * (of F * u) = -(of F * u)
    rw [← Matrix.mul_assoc, m.2.1, Matrix.neg_mul]
  · rw [(p μ F m).2, ← h.w899098 s a μ m.1]
    exact (p _ _ (v099498 (w304552 a) m (((w109143 n D μ₀ h₀).2.1 μ m.1).1 _ ((G D ℂ 2).neg_mem a)))).2
  · obtain ⟨C, N, b⟩ := h.w942977 μ m.1
    refine ⟨C, N, fun a ha => (congrArg _ (p _ _ (v099498 (w171211 ha) m (w448328 w109143 h₀ ⟨a, ha⟩ m.1))).2).trans_le ((b ⟨a, ha⟩).trans_eq ?_)⟩
    rw [abs_of_nonneg (by positivity)]
theorem w451250 {μ} (m : μ ∈ v202846 D μ₀) : w829812 (w497977 (v115716 D μ₀)) fun a => v708981 a.1⁻¹ *ᵥ μ := by
  obtain ⟨C, N, b⟩ := ((w109143 n D μ₀ h₀).2.1 μ m).2.2
  have k : w892880 (w497977 (v115716 D μ₀)) fun a => v708981 a.1 := fun i j => ⟨1, 1, fun a => (norm_real _).trans_le (by
    rw [one_mul, pow_one, Real.norm_eq_abs]; linarith [w701199 (fun i j => abs_nonneg (a.1 i j)) i j, le_abs_self (v115716 D μ₀ a)])⟩
  have p := ((v958648 1).add (w733006 fun i => k.w830936.w747341 (.const μ) toLin'.toLinearMap (LinearMap.proj i))).w857491 C N
  exact (w892880.w830936 (F := fun a : {a // w323984 D μ₀ a} => v708981 a.1⁻¹) fun i j => p.le fun a => (norm_real _).trans_le
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (b a.1 a.2 i j))).w747341 (.const μ) toLin'.toLinearMap
omit w109143 h₀ in
theorem w499379 {κ : Type} [Fintype κ] {p : w295602 n ℂ → κ → ℂ} (h : ∀ k, (fun z => p z.1 k) ∈
    v343061 {z : w295602 n ℂ × w196953 D μ₀ | w012146 D μ₀ z.1 z.2} fun z (p : _ × _) => z.2 p.1 p.2) {ψ : (κ → ℂ) → ℂ}
    (a : ∀ μ ∈ v202846 D μ₀, AnalyticAt ℂ ψ (p μ) ∧ ψ (p μ) = φ μ) : ∃ f : w196953 D μ₀ → ℂ, ∀ μ F, w012146 D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ := by
  obtain ⟨ω, q⟩ := w027559 h
  exact ⟨fun F => ψ (ω fun p => F p.1 p.2), fun μ F m => ⟨(a μ m.1).1.comp_of_eq' ((q (μ, F) m).1.comp_of_eq'
    ((ContinuousLinearMap.pi fun p : _ × _ => (ContinuousLinearMap.proj p.2).comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ => w295602 (w293545 D μ₀) ℂ) p.1)).analyticAt F) rfl) (q (μ, F) m).2, (congrArg ψ (q (μ, F) m).2).trans (a μ m.1).2⟩⟩
variable {g r : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲) (a : w481439) (x : w037870)
def v498322 (v : w295602 r ℚ) (i : Fin n) : ℚ := -(v ⬝ᵥ w582664 (e.ρ (Pi.single i 1)) *ᵥ v) / 2
omit w109143 h₀ in
theorem w173515 {R : Type} [Field R] [CharZero R] (v : w295602 r ℚ) (s : w295602 n R) :
    v508012 R (v498322 e v) ⬝ᵥ s = -(v508012 R v ⬝ᵥ w582664 (w723876 e R s) *ᵥ v508012 R v) / 2 := by
  rw [show w582664 (w723876 e R s) = ∑ i, s i • w246276 R (w582664 (e.ρ (Pi.single i 1))) by
    ext; simp [w582664, w723876, w246276, Fintype.linearCombination_apply, Matrix.sum_apply], sum_mulVec, dotProduct_sum, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, dotProduct_smul, w358567]
  simp only [v508012, v498322, dotProduct, smul_eq_mul]
  push_cast; ring
include a x
theorem w435763 (M : ℕ) (k) : w161820 D μ₀ (v498322 e (w228282.v821038 k.1)) fun μ => w228282.co M (e.σ μ).1 k := by
  obtain ⟨-, -, 𝓗, h1, -, -, h2, -⟩ := a.w382937 g r
  have w097175 := (h1 _).1 (h2 M k)
  have c := fun μ m => v081207 (v749107 e (μ := μ) m).1.1
  refine ⟨w499379 (p := fun μ => w074208 (e.σ μ).1) (fun p => (w425222 e a.G.f.w079153 a.l.w057649 a.l.w751528 w109143 h₀ x.ch x.aut).1 _ _) fun μ m =>
    ⟨w097175.1 _ ((c μ m).symm ▸ (v749107 e m).1 :), by rw [c μ m]⟩, fun μ m => ?_, fun s h μ m => ?_⟩
  · have := w609506 a.l.w057649 a.l.w176739 a.l.w751528 (fun b => (v749107 e (w448328 w109143 h₀ b m)).1) (by
      simp only [fun b => (v749107 e (w448328 w109143 h₀ b m)).2.2.2]
      exact w382937 ((w451250 w109143 h₀ m).v957874 ((2 * I) • w723876 e ℂ)))
      (fun b => w963695 e a.G.f.w079153 a.l.w057649 a.l.w751528 ((w109143 n D μ₀ h₀).1 _ _ b.2 b.2).2 m) w097175
    simpa only [fun b => c _ (w448328 w109143 h₀ b m)] using this
  · have h' := (G D ℂ 2).neg_mem h
    obtain ⟨-, p1, p2, w042049⟩ := shift e a.G.f.w079153 a.l.w057649 a.l.w751528 w109143 h₀ m h'
    rw [(((a.b.hB1 g r).1 _ (v749107 e (((w109143 n D μ₀ h₀).2.1 μ m).1 _ h')).1).2.2.2 M k).1, (((a.b.hB1 g r).1 _ (v749107 e m).1).2.2.2 M k).1,
      p1, p2, w042049, w173515, map_neg, show ∀ X : v460876 (g + r) ℂ, w582664 (-X) = -w582664 X from fun _ => rfl, add_mulVec, neg_mulVec, dotProduct_add,
      dotProduct_neg, add_div, w810138.ex, mul_add, Complex.exp_add, ← mul_assoc, mul_comm]
    rfl
theorem w528608 {θ} (h : θ ∈ B.D.w414667) : w161820 D μ₀ 0 fun μ => θ (e.σ μ).2 := by
  obtain ⟨ψ, p, q⟩ := ((x.w257646 B.D).2.1 θ h.1).2.1
  obtain ⟨C, N, b⟩ := h.2
  refine ⟨w499379 (fun k => (w425222 e a.G.f.w079153 a.l.w057649 a.l.w751528 w109143 h₀ x.ch x.aut).2 (LinearMap.proj k)) fun μ m =>
    ⟨p _ ⟨_, (v749107 e m).2.1, rfl⟩, (q _ (v749107 e m).2.1).symm⟩, fun μ m => ?_, fun s h μ m => ?_⟩
  · refine (((v958648 1).add (w733006 fun i => (w451250 w109143 h₀ m).v957874 (I • (w246276 ℂ e.α).mulVecLin) (LinearMap.proj i))).w857491 C N).le fun t =>
      (b _ (v749107 e (w448328 w109143 h₀ t m)).2.1).trans_eq ?_
    congr 3
    exact Eq.trans (by simp [Pi.norm_def, v337716]) (congrArg _ (v749107 e (w448328 w109143 h₀ t m)).2.2.1)
  · rw [(shift e a.G.f.w079153 a.l.w057649 a.l.w751528 w109143 h₀ m ((G D ℂ 2).neg_mem h)).1, w183066, one_mul]
theorem w433704 (M : ℕ) (k) : ∃ χ f, w951978 D μ₀ 0 χ f ∧ ∀ μ F, w012146 D μ₀ μ F → f F = w228282.co M (e.σ μ).1 k :=
  ⟨_, (w435763 w109143 h₀ e a x M k).v144078 w109143 h₀⟩
theorem w337657 {θ} (h : θ ∈ B.D.w414667) : ∃ f, w951978 D μ₀ 0 0 f ∧ ∀ μ F, w012146 D μ₀ μ F → f F = θ (e.σ μ).2 :=
  (w528608 w109143 h₀ e a x h).v144078 w109143 h₀
omit h₀ in
theorem w131841 : w549248 := fun g => ⟨1, one_pos, fun M _ _ r 𝔲 𝒟 _ B κ _ θ 𝒯 b n D μ₀ e Γ h₀ _ W ⟨T, s, w638097⟩ => ⟨T, fun F m => by
  classical
  obtain ⟨k, P, hP, -, rfl⟩ := s m
  obtain ⟨χ, G, t⟩ : ∃ χ : Fin 𝒟.n × κ → w295602 n ℚ, (∀ i, w161820 D μ₀ (χ i) fun μ => w892357.w228768 𝒟.θ θ (e.σ μ) i) ∧
      ∀ y ∈ D.u, ∀ i j, χ i ⬝ᵥ y = χ j ⬝ᵥ y := by
    refine ⟨_, fun i => (w161820.v454453 (w435763 w109143 h₀ e a x M) (𝒟.α i.1) _).mul (w528608 w109143 h₀ e a x (b.w499379 i.2)), fun y m i j => ?_⟩
    obtain ⟨S, hS, q⟩ := ((a.l.w057649 g r).2.2.1 𝔲 _).1 ((e.w419095.2 _).2 ⟨y, m, rfl⟩)
    have := fun v => w173515 e v y
    simp only [w457702, w860369, q, w666724] at this
    simp only [add_zero, sum_dotProduct, smul_dotProduct, this]
    simp only [nsmul_eq_mul, ← mul_div_assoc, mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]
    exact congrArg (-· / 2) ((𝒟.hom _ _).2 S hS)
  let ι := fun β : Fin 𝒟.n × κ →₀ ℕ => 0 + ∑ i ∈ β.support, β i • χ i
  choose f p q using fun c => (w161820.v078602 (χ := c) (P.support.filter (ι · = c))
    (φ := fun β μ => P.coeff β * ∏ i ∈ β.support, w892357.w228768 𝒟.θ θ (e.σ μ) i ^ β i) fun β m => by
      rw [← (Finset.mem_filter.1 m).2]; exact (w161820.c _).mul (w161820.v454453 G β β.support)).v144078 w109143 h₀
  refine ⟨0, P.support.image ι, f, fun c m => ⟨p c, fun c' m' y u => ?_⟩, fun μ F h => ?_⟩
  · obtain ⟨τ, z⟩ : ∃ τ, ∀ i, χ i ⬝ᵥ y = τ := (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => t y u i j⟩
    suffices ∀ c ∈ P.support.image ι, c ⬝ᵥ y = k • τ from (this c m).trans (this c' m').symm
    refine Finset.forall_mem_image.2 fun β m => ?_
    simp only [ι, zero_add, sum_dotProduct, smul_dotProduct, z, ← Finset.sum_smul, ← hP.degree_eq_sum_deg_support m]
  · simp only [fun c => q c μ F h]
    rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem ι m, MvPolynomial.eval_eq], w638097⟩⟩
end w175273.w205455
