import P.M42829
import P.M94583
import P.M97268

set_option autoImplicit false
noncomputable section
namespace w837530.v821721
open Matrix Complex w581521 w581521.L w175273 w175273.S w175273.w205455 w175273.w129794 w175273.w892357 MvPolynomial
open w228282 (w833695 v708981)
open w581521.w964983 (v376252 v930430)
variable {n : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {χ χ' : w295602 n ℚ} {φ φ' : w295602 n ℂ → ℂ} {Γ : Subgroup (w473129 n)}

theorem w425964 {δ V} (h : V ⊆ v202846 D μ₀) (k : ∀ μ ∈ v202846 D μ₀, μ ∉ V → ∃ F ∈ w281062 D μ₀ Γ δ, F μ ≠ 0 ∧ ∀ ν ∈ V, F ν = 0) :
    v468098 D μ₀ Γ δ V := ⟨{F ∈ w281062 D μ₀ Γ δ | ∀ ν ∈ V, F ν = 0}, fun _ => And.left, Set.ext fun μ =>
  ⟨fun m => ⟨h m, fun _ p => p.2 μ m⟩, fun m => by_contra fun c => let ⟨F, a, b, d⟩ := k μ m.1 c; b (m.2 F ⟨a, d⟩)⟩⟩
structure w132257 (D : w194980 n) (μ₀ : w295602 n ℂ) (χ : w295602 n ℚ) (φ : w295602 n ℂ → ℂ) : Prop where
  ho : ∃ f : w196953 D μ₀ → ℂ, ∀ μ F, w012146 D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ
  w899098 : ∀ s ∈ G D ℂ 2, ∀ μ ∈ v202846 D μ₀, φ ((1 + ad D.L ℂ (-s)) *ᵥ μ) = w228282.w221971 (v508012 ℂ χ ⬝ᵥ s) * φ μ
theorem w132257.mul (h : w132257 D μ₀ χ φ) (h' : w132257 D μ₀ χ' φ') : w132257 D μ₀ (χ + χ') fun μ => φ μ * φ' μ :=
  ⟨h.ho.elim fun f p => h'.ho.elim fun f' q => ⟨f * f', fun μ F m => ⟨(p μ F m).1.mul (q μ F m).1,
    congrArg₂ (· * ·) (p μ F m).2 (q μ F m).2⟩⟩, fun s a μ m => by
      rw [h.w899098 s a μ m, h'.w899098 s a μ m, show v508012 ℂ (χ + χ') = v508012 ℂ χ + v508012 ℂ χ' from funext fun _ => Rat.cast_add _ _, add_dotProduct,
        w228282.w221971, w228282.w221971, w228282.w221971, mul_add, Complex.exp_add, mul_mul_mul_comm]⟩
def w630828 (w i : ℕ) (χ : w295602 n ℚ) : Prop := ∀ k, ∃ z : ℤ, z.natAbs ≤ i * (w * w.factorial) ∧ χ k = z / (w.factorial : ℕ)
theorem w190203 (w i : ℕ) : w630828 w i (0 : w295602 n ℚ) := fun _ => ⟨0, Nat.zero_le _, by simp⟩
theorem w094685 {w : ℕ} (h : ∀ k, w399838.w384056 w (χ k)) : w630828 w 1 χ := fun k => by
  obtain ⟨a, d, p, d0, q, e⟩ := w399838.B.w583580.1 (h k)
  obtain ⟨c, b⟩ := Nat.dvd_factorial d0 q
  have c0 : c ≠ 0 := right_ne_zero_of_mul (b ▸ w.factorial_ne_zero)
  refine ⟨a * c, by
    rw [Int.natAbs_mul, Int.natAbs_natCast, one_mul]; exact Nat.mul_le_mul p (b ▸ Nat.le_mul_of_pos_left c d0), ?_⟩
  rw [e, b, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 c0)]
section
variable {κ κ' : Type} [Fintype κ] [Fintype κ'] (D μ₀) (u : w295602 n ℂ → κ → ℂ) (v : w295602 n ℂ → κ' → ℂ) (w : ℕ)
structure w193074 (i j : ℕ) (χ : w295602 n ℚ) (φ : w295602 n ℂ → ℂ) : Prop where
  w552813 : w132257 D μ₀ χ φ
  ht : w630828 w i χ
  law : ∀ μ μ' (s s' : ℂ), u μ = s • u μ' → v μ = s' • v μ' → φ μ = s ^ i * s' ^ j * φ μ'
  w236842 : ∃ C : ℝ, 0 ≤ C ∧ ∀ μ, ‖φ μ‖ ≤ C * ‖u μ‖ ^ i * ‖v μ‖ ^ j
variable {D μ₀ u v w} {i j i' j' k : ℕ} {ι : Type}
theorem w193074.c (c : ℂ) : w193074 D μ₀ u v w 0 0 0 fun _ => c :=
  ⟨⟨(w161820.c c).ho, (w161820.c c).w899098⟩, w190203 w 0, fun _ _ _ _ _ _ => by simp, ‖c‖, norm_nonneg c, fun _ => by simp⟩
theorem w193074.mul (h : w193074 D μ₀ u v w i j χ φ) (h' : w193074 D μ₀ u v w i' j' χ' φ') :
    w193074 D μ₀ u v w (i + i') (j + j') (χ + χ') fun μ => φ μ * φ' μ := by
  obtain ⟨C, p, b⟩ := h.w236842
  obtain ⟨C', p', b'⟩ := h'.w236842
  refine ⟨h.w552813.mul h'.w552813, fun k => ?_, fun μ μ' s s' x y => by rw [h.law μ μ' s s' x y, h'.law μ μ' s s' x y]; ring, C * C',
    mul_nonneg p p', fun μ => (norm_mul_le _ _).trans ((mul_le_mul (b μ) (b' μ) (norm_nonneg _) (by positivity)).trans_eq (by ring))⟩
  obtain ⟨z, x, y⟩ := h.ht k
  obtain ⟨z', x', y'⟩ := h'.ht k
  exact ⟨z + z', (Int.natAbs_add_le _ _).trans ((add_le_add x x').trans_eq (add_mul _ _ _).symm), by
    rw [Pi.add_apply, y, y', Int.cast_add, add_div]⟩
theorem w193074.pow (h : w193074 D μ₀ u v w i j χ φ) (k : ℕ) : w193074 D μ₀ u v w (k * i) (k * j) (k • χ) fun μ => φ μ ^ k := by
  induction k with
  | zero => simpa using w193074.c 1
  | succ k w919495 => simpa only [pow_succ, succ_nsmul, Nat.succ_mul] using w919495.mul h
theorem w193074.v078602 (q : w630828 w i χ) (t : Finset ι) {φ : ι → w295602 n ℂ → ℂ} (h : ∀ x ∈ t, w193074 D μ₀ u v w i j χ (φ x)) :
    w193074 D μ₀ u v w i j χ fun μ => ∑ x ∈ t, φ x μ :=
  Finset.sum_fn t φ ▸ Finset.sum_induction φ (w193074 D μ₀ u v w i j χ) (fun _ _ h h' => ⟨⟨h.w552813.ho.elim fun f p => h'.w552813.ho.elim fun f' q =>
    ⟨f + f', fun μ F m => ⟨(p μ F m).1.add (q μ F m).1, congrArg₂ (· + ·) (p μ F m).2 (q μ F m).2⟩⟩,
      fun s a μ m => by rw [Pi.add_apply, h.w552813.w899098 s a μ m, h'.w552813.w899098 s a μ m, Pi.add_apply, mul_add]⟩, q,
      fun μ μ' s s' x y => by rw [Pi.add_apply, h.law μ μ' s s' x y, h'.law μ μ' s s' x y, Pi.add_apply, mul_add],
      h.w236842.elim fun C b => h'.w236842.elim fun C' b' => ⟨C + C', add_nonneg b.1 b'.1, fun μ =>
        (norm_add_le_of_le (b.2 μ) (b'.2 μ)).trans_eq (by ring)⟩⟩)
    ⟨⟨(w161820.c 0).ho, fun _ _ _ _ => (mul_zero _).symm⟩, q, fun _ _ _ _ _ _ => (mul_zero _).symm, 0, le_rfl, fun _ => by simp⟩ h
variable {χ : ι → w295602 n ℚ} {φ : ι → w295602 n ℂ → ℂ} (h : ∀ x, w193074 D μ₀ u v w i j (χ x) (φ x))
include h
theorem w193074.v454453 (β : ι → ℕ) (t : Finset ι) :
    w193074 D μ₀ u v w ((∑ x ∈ t, β x) * i) ((∑ x ∈ t, β x) * j) (∑ x ∈ t, β x • χ x) fun μ => ∏ x ∈ t, φ x μ ^ β x := by
  induction t using Finset.cons_induction with
  | empty => simpa using w193074.c 1
  | cons x t _ ih => simpa only [Finset.sum_cons, Finset.prod_cons, add_mul] using ((h x).pow _).mul ih
theorem w193074.w780666 {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k) {β} (m : β ∈ P.support) : w193074 D μ₀ u v w (k * i) (k * j)
    (∑ x ∈ β.support, β x • χ x) fun μ => P.coeff β * ∏ x ∈ β.support, φ x μ ^ β x := by
  simpa only [zero_add, ← hP.degree_eq_sum_deg_support m] using (w193074.c _).mul (w193074.v454453 h β β.support)
theorem w193074.v892529 {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k) (h' : w193074 D μ₀ u v w i' j' χ' φ') :
    ∃ (s : Finset (w295602 n ℚ)) (ψ : w295602 n ℚ → w295602 n ℂ → ℂ), (∀ c ∈ s, w193074 D μ₀ u v w (k * i + i') (k * j + j') c (ψ c)) ∧
      ∀ μ, ∑ c ∈ s, ψ c μ = eval (φ · μ) P * φ' μ := by
  classical
  let f := fun β : ι →₀ ℕ => ∑ x ∈ β.support, β x • χ x + χ'
  refine ⟨P.support.image f, fun c μ => ∑ β ∈ P.support.filter (f · = c), (P.coeff β * ∏ x ∈ β.support, φ x μ ^ β x) * φ' μ,
    Finset.forall_mem_image.2 fun β m => .v078602 ((w193074.w780666 h hP m).mul h').ht _ fun β' m' => ?_, fun μ => by
      rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem f m, eval_eq, Finset.sum_mul]⟩
  exact (congrArg (w193074 D μ₀ u v w _ _ · _) (Finset.mem_filter.1 m').2).mp ((w193074.w780666 h hP (Finset.mem_filter.1 m').1).mul h')
end
theorem w433380 {k f} (h : w232148 D μ₀ Γ k χ f) : w232148 D.v906890 μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem w627413 {a b : Type} [Fintype a] [Fintype b] (s : MvPolynomial (a × b) ℂ) (F : a → b → ℂ) :
    AnalyticAt ℂ (fun F : a → b → ℂ => w743629 s (of F)) F := by
  simpa only [w743629, coe_aeval_eq_eval, aeval_eq_eval, of_apply] using AnalyticAt.aeval_mvPolynomial (f := fun (F : a → b → ℂ) (i : a × b) => F i.1 i.2)
    (fun i => ((ContinuousLinearMap.proj i.2).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => b → ℂ) i.1)).analyticAt F) s
theorem w955569 {y z : ℝ} (h : y ^ 2 ≤ z) : y ≤ 1 + z := by nlinarith [sq_nonneg (y - 1), sq_nonneg y]
variable (a : w481439) (x : w037870) (w109143 : w781405) (h₀ : μ₀ ∈ w715738 D) {g r : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)
include a w109143 h₀
include x in
theorem w694096 {θ} (h : B.D.w750543 θ) : w132257 D μ₀ 0 fun μ => θ (e.σ μ).2 := by
  obtain ⟨ψ, p, q⟩ := ((x.w257646 B.D).2.1 θ h).2.1
  refine ⟨w499379 (fun k => (w425222 e a.G.f.w079153 a.l.w057649 a.l.w751528 w109143 h₀ x.ch x.aut).2 (LinearMap.proj k)) fun μ m =>
    ⟨p _ ⟨_, (v749107 e m).2.1, rfl⟩, (q _ (v749107 e m).2.1).symm⟩, fun s h μ m => ?_⟩
  rw [(shift e a.G.f.w079153 a.l.w057649 a.l.w751528 w109143 h₀ m ((G D ℂ 2).neg_mem h)).1, w183066, one_mul]
end w837530.v821721
