module

public import P.M43134
public import P.M29626
public import P.M09981

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w283413
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : w974874 B} {ε γ₀ G : ℝ} {R : Set v297605}
  (F : Flat) (hD : D.w767388 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.v048733 b ⊆ R)

def w399316 (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, w492940 hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.w392221 j), w492940 hR _⟩) fun j => ⟨D.w555256 j, w839152 hD hc hR j⟩))

theorem w308574 (y : V → R) : Subtype.val ∘ w399316 hD hc hR y = D.w357705 (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

theorem w856473 (hG : 0 < G) (ψ : w838692 (R ⊕ D.J) B G) {F' : v412880 (R ⊕ D.J)} (hF' : ψ.w024565 F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.v663963 .inl).I b fun h : {h // w925635 D h = b} => w053222 hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // w925635 D h = b} => Sum.map (w399316 hD hc hR y) id (w484628 D h)) +
        ∑ j, F'.d (.inr j) (.inl (w053222 hD hc hR t (.inr j))) := by
  refine (sum_le_sum fun b _ => ψ.w573331 hG hF' b
    (fun h : {h // w925635 D h = b} => Sum.map (w399316 hD hc hR y) id (w484628 D h)) _).trans (le_of_eq ?_)
  rw [sum_add_distrib, add_right_inj]
  refine (Fintype.sum_fiberwise (w925635 D) fun h =>
    F'.d (Sum.map (w399316 hD hc hR y) id (w484628 D h)) (.inl (w053222 hD hc hR t h))).trans ?_
  rw [Fintype.sum_sum_type, sum_eq_zero, zero_add]
  · rfl
  · exact fun a _ => F'.w471543 _

include hD in
theorem w783982 (t : D.J → Set.Icc (0 : ℝ) 1) : w602506 D (fun j => t j) ≤ ∑ j, t j * D.γ j := by
  rw [← sum_fiberwise univ D.w860584]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]

variable {w084172 w806956 : Type} {Dc : D.J → Type} [Fintype w084172] [Nonempty w084172] [Fintype w806956] [Nonempty w806956]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

theorem w386113 (hG : 0 < G) {T : w889322 B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (w605702 : Real.log (Fintype.card w084172) = lam) (hM : Real.log (Fintype.card w806956) = M) (hκ : κ ≤ lam) (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.v725453 j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (w138088 : ∀ j, ρ + lam * (D.v725453 j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : w838692 (R ⊕ D.J) B G) (hψ : ψ.w024565 F.tov412880 Subtype.val Sum.inl) : ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, w772680 (D.v048733 b) + M * ∑ j, D.v725453 j +
        ((ψ.v663963 .inl).val T y + lam * ∑ b, w481695 hD hc hR (ψ.v663963 .inl) t b) - κ * w602506 D (fun j => t j) -
        ρ * ∑ j, (D.v725453 j + lam) ≤ ψ.val (v482225 D w084172 w806956 Dc T) (Sum.map (w399316 hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.w957943 hG
  have w740422 : 0 ≤ lam := w605702 ▸ Real.log_natCast_nonneg _
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : v297605) q := fun p q => by
    have w107972 : F'.v663963 Sum.inl = F.tov412880.v663963 Subtype.val :=
      v412880.ext (funext fun x => (hF' x.T (Sum.inl ∘ x.y)).symm.trans (hψ x.T x.y))
    rw [← v412880.w153851, w107972, v412880.w153851, F.w749239]
  have w286148 : ∀ j, ∃ t : Set.Icc (0 : ℝ) 1,
      M * D.v725453 j + t * ((lam - κ) * D.γ j) - (ρ * D.v725453 j + lam * ρ) +
        lam * F'.d (.inr j) (.inl (w053222 hD hc hR (fun _ => t) (.inr j))) ≤
      F'.d (.inl (w399316 hD hc hR y (.inr (.inr (.inl j))))) (.inr j) * Real.log (Fintype.card (Dc j)) +
        F'.d (.inr j) (.inl (w399316 hD hc hR y (.inr (.inr (.inr j))))) * M := fun j => by
    refine w149267 F' _ _ _ (fun t => .inl (w053222 hD hc hR (fun _ => t) (.inr j))) (hD.w799936 j) (hd _ _)
      (fun t => ?_) hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.w549927 j)) hρ.le w740422 (w138088 j)
    rw [hd, hd]
    refine ⟨(dist_left_lineMap _ _ _).trans ?_, (dist_lineMap_right _ _ _).trans ?_⟩
    · rw [Real.norm_of_nonneg t.2.1]
      rfl
    · rw [Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      rfl
  choose t ht using w286148
  refine ⟨t, le_trans ?_ (w699104 D w084172 w806956 Dc hG ψ hF' h0 _)⟩
  have h1 := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have h2 := mul_le_mul_of_nonneg_left (w856473 hD hc hR hG ψ hF' y t) w740422
  have h3 := mul_le_mul_of_nonneg_left (w783982 hD t) (sub_nonneg.2 hκ)
  have e1 : ∑ j, (M * D.v725453 j + t j * ((lam - κ) * D.γ j) - (ρ * D.v725453 j + lam * ρ) +
      lam * F'.d (.inr j) (.inl (w053222 hD hc hR (fun _ => t j) (.inr j)))) =
      M * ∑ j, D.v725453 j + (lam - κ) * ∑ j, t j * D.γ j - ρ * ∑ j, (D.v725453 j + lam) +
        lam * ∑ j, F'.d (.inr j) (.inl (w053222 hD hc hR t (.inr j))) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show w053222 hD hc hR (fun _ => t j) (.inr j) = w053222 hD hc hR t (.inr j) from rfl]
    ring
  have e2 : (ψ.v663963 .inl).val T y = ψ.val T fun v => Sum.map (w399316 hD hc hR y) id (.inl (.inl v)) := rfl
  rw [e1] at h1
  simp only [w481695, w602506, sum_sub_distrib] at h3 ⊢
  rw [w605702, hM, e2]
  simp only [Sum.map_inl, Sum.map_inr, id] at h1 h2 ⊢
  linarith

theorem w289244 (hD : D.w767388 ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.v725453 j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧ ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.v725453 j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.v725453 j := by
  have w463900 := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := eventually_all.2 fun j => w463900.eventually_ge_atTop (ρ + lam * (D.v725453 j / (4 * ρ) + 1 / 2))
  obtain ⟨m, hm0, hm1, w304552⟩ := ((eventually_gt_atTop 0).and (h1.and (w731965 hρ))).exists
  choose d hd using fun j => w304552 ((lam - κ) * D.γ j / D.v725453 j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.w549927 j)) (hD.w799936 j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section w250658
variable {n : ℕ} (u : B → (Fin n → Z × w084172) → Fin n → W) (θ : B → (Fin n → Z × w084172) → ℚ)
  (φ : D.J → (∀ p, Fin n → w701001 D w084172 w806956 Dc X p) → ℚ) (x₀ : ∀ p, Fin n → w701001 D w084172 w806956 Dc X p)

private theorem w004606 (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Subsingleton.elim inst Pi.instFintype, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem w925376 : ∑ b, (w477324 u θ φ x₀).v125779 b =
    n * (Real.log (Fintype.card w084172) * ∑ b, w772680 (D.v048733 b) + Real.log (Fintype.card w806956) * ∑ j, D.v725453 j) := by
  have h1 : Real.log (Fintype.card (w477324 u θ φ x₀).w084172) = n * Real.log (Fintype.card w084172) := w004606 ..
  have h2 : Real.log (Fintype.card (w477324 u θ φ x₀).w806956) = n * Real.log (Fintype.card w806956) := w004606 ..
  simp only [w771790.v125779, h1, h2, sum_add_distrib, ← mul_sum, sum_fiberwise]
  ring

theorem w848904 (hD : D.w767388 ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card w806956) + (Real.log (Fintype.card w084172) - κ) * D.γ j / D.v725453 j) (i : D.C) :
    κ * n * D.w476309 i ≤ (w477324 u θ φ x₀).w542240 i := by
  have h1 : Real.log (Fintype.card (w477324 u θ φ x₀).w084172) = n * Real.log (Fintype.card w084172) := w004606 ..
  have h2 : Real.log (Fintype.card (w477324 u θ φ x₀).w806956) = n * Real.log (Fintype.card w806956) := w004606 ..
  have h3 : ∀ j, Real.log (Fintype.card ((w477324 u θ φ x₀).Dc j)) = n * Real.log (Fintype.card (Dc j)) :=
    fun j => w004606 ..
  simp only [w771790.w542240, h1, h2, h3, w974874.w476309, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h4 := mul_le_mul_of_nonneg_left (ha j) (hD.w799936 j).le
  rw [mul_add, mul_div_cancel₀ _ (hD.w799936 j).ne'] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
  linarith

end w250658

theorem w530790 (y : V → v297605) (V' : Type) [Fintype V'] [DecidableEq V'] (y' : V' → w349048 y) :
    F.g (Subtype.val ∘ y') ≤ Flat.w844658 y := by
  rcases isEmpty_or_nonempty V' with h | h
  · rw [v412880.g, F.w995867 _ _ fun u => h.elim u, zero_div]
    exact w680041 y
  · exact (F.w171576 _).trans (w451163 _ _ fun v => (y' v).2)

theorem w547360 {T : w889322 B Z W V X} {y : V → v297605} (h0 : T ≠ 0) (hy : 0 < Flat.w844658 y) (hD : D.w767388 ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.v048733 b ⊆ w349048 y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : w838692 (w349048 y) B (Flat.w844658 y)),
      w668408 F (fun b => convexHull ℝ (D.w268908 (fun j => t j) b)) ψ →
        e₀ + κ * w602506 D (fun j => t j) ≤ ψ.val T (w186413 y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : w771790 D (Fin n → Z) (Fin n → W), t.w088085 (T.w857491 n) ≠ 0 ∧ (∀ i, κ * n * D.w476309 i ≤ t.w542240 i) ∧
      ∑ b, t.v125779 b + n * (e₀ - ε') ≤ F.val (w156992 (t.w088085 (T.w857491 n)) (D.w357705 y)) := by
  have hc : Convex ℝ (w349048 y) := convex_convexHull _ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hV
    have := not_nonempty_iff.1 hV
    exact hy.ne' ((w119177 y (fun _ : V => 0) (by simp only [Set.range_eq_empty])).trans (w848425 0))
  obtain ⟨l₀, hl₀⟩ := w053686 F hD hc hR hγ hy T (w186413 y) hκ (by positivity : 0 < ε' / 3) h
  have w463900 := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨l, w308160, w239942, w667311⟩ :=
    ((eventually_gt_atTop 0).and ((w463900.eventually_ge_atTop κ).and (w463900.eventually_ge_atTop l₀))).exists
  replace w239942 : κ ≤ Real.log l := w239942
  replace w667311 : l₀ ≤ Real.log l := w667311
  have hsum : 0 ≤ ∑ j, (D.v725453 j + Real.log l) :=
    sum_nonneg fun j _ => add_nonneg (hD.w799936 j).le (Real.log_natCast_nonneg l)
  obtain ⟨ρ, hρ, w639922⟩ : ∃ ρ > 0, ρ * ∑ j, (D.v725453 j + Real.log l) ≤ ε' / 3 := by
    refine ⟨ε' / 3 / (∑ j, (D.v725453 j + Real.log l) + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨m, hm0, hm, d, hd⟩ := w289244 hD w239942 hρ
  have : NeZero l := ⟨w308160.ne'⟩
  have : NeZero m := ⟨hm0.ne'⟩
  have : ∀ j, NeZero (d j) := fun j => ⟨(hd j).1.ne'⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ, hle⟩ := w758484 F.tov412880 Subtype.val hy (w530790 F y) (w186413 y v₀)
    (w222984 D (Fin l) (Fin m) (fun j => Fin (d j)) h0) (Sum.map (w399316 hD hc hR (w186413 y)) id)
    (Real.log l * ∑ b, w772680 (D.v048733 b) + Real.log m * ∑ j, D.v725453 j + (e₀ - ε')) fun n u θ φ hn hφ w713276 => by
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 w713276
      have heq := w432989 T (w399316 hD hc hR (w186413 y)) u θ hφ x₀
      have hact : (w477324 u θ φ x₀).w088085 (T.w857491 n) ≠ 0 := fun h => hx₀ (by rw [heq, h]; rfl)
      have h1 := hcon n hn _ hact (w848904 u θ φ x₀ hD fun j => by simpa using (hd j).2.2)
      refine (F.tov412880.w493881 Sum.inl _ _ (fun _ _ => 1) (w487444 u θ φ x₀)
        (fun z => by rw [prod_const_one, one_mul, heq]) _).trans ?_
      rw [w925376, Fintype.card_fin, Fintype.card_fin, ← mul_add] at h1
      have w618899 := w308574 hD hc hR (w186413 y)
      exact (congrArg (fun p => F.val (w156992 _ p)) w618899).trans_le h1.le
  obtain ⟨t, ht⟩ := w386113 F hD hc hR (w084172 := Fin l) (w806956 := Fin m) (Dc := fun j => Fin (d j)) hy h0
    (w186413 y) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) w239942 hρ
    (fun j => by simpa using (hd j).2.1) hm ψ hψ
  have hψ' : (ψ.v663963 Sum.inl).w024565 F.tov412880 Subtype.val id := fun S y' => hψ S y'
  have h1 := hl₀ t _ hψ'
  have h2 := mul_le_mul_of_nonneg_right w667311 (sum_nonneg fun b (_ : b ∈ univ) => w627281 F hD hc hR hγ hψ' t b)
  linarith

theorem w157954 (T : w889322 B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.w857491 q).w857491 n z w x = T.w857491 (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [w889322.w857491]
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.symm.prod_comp]
  rfl

theorem w167586 {T : w889322 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.w857491 n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => w825182 hw n (congrFun (congrFun h fun b _ => z b) fun b _ => w b)

end w357961.v174784.w283413
