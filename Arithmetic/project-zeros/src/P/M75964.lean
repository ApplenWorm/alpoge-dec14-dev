module

public import P.M43134
public import P.M29626
public import P.M09981

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w283413
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {D : w974874 B} {ε γ₀ G : ℝ} {R : Set v297605}
  (F : Flat) (hD : D.w767388 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.v048733 b ⊆ R)

def w399316 (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, w492940 hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.w392221 j), w492940 hR _⟩) fun j => ⟨D.w555256 j, w839152 hD hc hR j⟩))

theorem w308574 (y : V → R) : Subtype.val ∘ w399316 hD hc hR y = D.w357705 (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

theorem w856473 (hG : 0 < G) (ψ : w838692 (R ⊕ D.J) B G) {F' : v412880 (R ⊕ D.J)}
    (hF' : ψ.w024565 F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.v663963 .inl).I b fun h : {h // w925635 D h = b} => w053222 hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // w925635 D h = b} => Sum.map (w399316 hD hc hR y) id (w484628 D h)) +
        ∑ j, F'.d (.inr j) (.inl (w053222 hD hc hR t (.inr j))) := by
  let f : w396639 D → R ⊕ D.J := fun h => Sum.map (w399316 hD hc hR y) id (w484628 D h)
  let g : w396639 D → R ⊕ D.J := fun h => .inl (w053222 hD hc hR t h)
  have key : ∀ b, ((ψ.v663963 .inl).I b fun h : {h // w925635 D h = b} => w053222 hD hc hR t h) ≤
      (ψ.I b fun h : {h // w925635 D h = b} => f h) + ∑ h : {h // w925635 D h = b}, F'.d (f h) (g h) :=
    fun b => le_of_eq_of_le rfl
      (ψ.w573331 hG hF' b (fun h : {h // w925635 D h = b} => f h) fun h => g h)
  refine (sum_le_sum fun b _ => key b).trans_eq ?_
  rw [sum_add_distrib, Fintype.sum_fiberwise (w925635 D) fun h => F'.d (f h) (g h),
    Fintype.sum_sum_type]
  simp [f, g, w484628, w399316, w053222, w536946, v412880.w471543]

include hD in
theorem w783982 (t : D.J → Set.Icc (0 : ℝ) 1) :
    w602506 D (fun j => t j) ≤ ∑ j, t j * D.γ j := by
  rw [w602506, ← Finset.sum_fiberwise univ D.w860584 fun j => (t j : ℝ) * D.γ j]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]

variable {w084172 w806956 : Type} {Dc : D.J → Type} [Fintype w084172] [Nonempty w084172] [Fintype w806956] [Nonempty w806956]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

theorem w386113 (hG : 0 < G) {T : w889322 B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (w605702 : Real.log (Fintype.card w084172) = lam) (hM : Real.log (Fintype.card w806956) = M) (hκ : κ ≤ lam)
    (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.v725453 j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (w138088 : ∀ j, ρ + lam * (D.v725453 j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : w838692 (R ⊕ D.J) B G) (hψ : ψ.w024565 F.tov412880 Subtype.val Sum.inl) :
    ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, w772680 (D.v048733 b) + M * ∑ j, D.v725453 j +
        ((ψ.v663963 .inl).val T y + lam * ∑ b, w481695 hD hc hR (ψ.v663963 .inl) t b) -
        κ * w602506 D (fun j => t j) -
        ρ * ∑ j, (D.v725453 j + lam) ≤ ψ.val (v482225 D w084172 w806956 Dc T) (Sum.map (w399316 hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.w957943 hG
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : v297605) q := fun p q => by
    rw [← v412880.w153851 F' Sum.inl p q, show F'.v663963 Sum.inl = F.v663963 Subtype.val from
      v412880.ext (funext fun x => by
        rcases x with ⟨V', X', T', y'⟩
        exact (hF' T' (Sum.inl ∘ y')).symm.trans (hψ T' y')), v412880.w153851, F.w749239]
  have hl : 0 ≤ lam := by rw [← w605702]; exact Real.log_natCast_nonneg _
  choose t ht using fun j => w149267 F' (.inl (w399316 hD hc hR y (.inr (.inr (.inl j))))) (.inr j)
    (.inl (w399316 hD hc hR y (.inr (.inr (.inr j)))))
    (fun s => .inl ⟨D.w578634 j s, hc.lineMap_mem (w492940 hR _) (w839152 hD hc hR j) s.2⟩)
    (hD.w799936 j) (hd _ _) (fun s => ⟨(hd _ _).trans ((dist_left_lineMap _ _ _).trans
      (by rw [Real.norm_eq_abs, abs_of_nonneg s.2.1]; rfl)), (hd _ _).trans
      ((dist_lineMap_right _ _ _).trans
        (by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2)]; rfl))⟩)
    hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.w549927 j)) hρ.le hl (w138088 j)
  refine ⟨t, ?_⟩
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have hobj := w699104 D w084172 w806956 Dc hG ψ hF' h0 (Sum.map (w399316 hD hc hR y) id)
  have w399197 := w856473 hD hc hR hG ψ hF' y t
  have w799057 := mul_le_mul_of_nonneg_left (w783982 hD t) (sub_nonneg.2 hκ)
  rw [w605702, hM] at hobj
  simp only [w481695, w602506, w053222, w536946, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id_eq,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_left_comm _ (lam - κ)]
    at hsum hobj w399197 w799057 ⊢
  have e : (ψ.v663963 .inl).val T y = ψ.val T fun v => .inl (w399316 hD hc hR y (.inl v)) := rfl
  linarith [mul_le_mul_of_nonneg_left w399197 hl]

theorem w289244 (hD : D.w767388 ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.v725453 j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧
      ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.v725453 j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.v725453 j := by
  have w463900 : ∀ c : ℝ, ∀ᶠ m : ℕ in atTop, c ≤ Real.log m := fun c =>
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  obtain ⟨m, hm0, hm1, w304552⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun j =>
    w463900 (ρ + lam * (D.v725453 j / (4 * ρ) + 1 / 2))).and (w731965 hρ))).exists
  choose d hd using fun j => w304552 ((lam - κ) * D.γ j / D.v725453 j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.w549927 j)) (hD.w799936 j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section w250658
variable {n : ℕ} (u : B → (Fin n → Z × w084172) → Fin n → W) (θ : B → (Fin n → Z × w084172) → ℚ)
  (φ : D.J → (∀ p, Fin n → w701001 D w084172 w806956 Dc X p) → ℚ) (x₀ : ∀ p, Fin n → w701001 D w084172 w806956 Dc X p)

private theorem w004606 (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem w925376 : ∑ b, (w477324 u θ φ x₀).v125779 b =
    n * (Real.log (Fintype.card w084172) * ∑ b, w772680 (D.v048733 b) +
      Real.log (Fintype.card w806956) * ∑ j, D.v725453 j) := by
  have h : ∀ b, (w477324 u θ φ x₀).v125779 b = n * (Real.log (Fintype.card w084172) * w772680 (D.v048733 b) +
      Real.log (Fintype.card w806956) * ∑ j with D.w860584 j = b, D.v725453 j) := fun b => by
    dsimp only [w771790.v125779, w477324]
    rw [w004606, w004606]; ring
  rw [sum_congr rfl fun b _ => h b, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    Finset.sum_fiberwise]

theorem w848904 (hD : D.w767388 ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card w806956) + (Real.log (Fintype.card w084172) - κ) * D.γ j / D.v725453 j) (i : D.C) :
    κ * n * D.w476309 i ≤ (w477324 u θ φ x₀).w542240 i := by
  dsimp only [w771790.w542240, w477324]
  rw [w004606, w004606, w974874.w476309, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [w004606]
  have hL := hD.w799936 j
  have h1 : D.v725453 j * Real.log (Fintype.card (Dc j)) ≤
      D.v725453 j * Real.log (Fintype.card w806956) + (Real.log (Fintype.card w084172) - κ) * D.γ j := by
    have := mul_le_mul_of_nonneg_left (ha j) hL.le
    rwa [mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hL.ne'] at this
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

end w250658

theorem w530790 (y : V → v297605) (V' : Type) [Fintype V'] [DecidableEq V'] (y' : V' → w349048 y) :
    F.g (Subtype.val ∘ y') ≤ Flat.w844658 y := by
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [v412880.g, F.w995867 _ _ fun u => isEmptyElim u, zero_div]
    exact w680041 y
  · refine (F.w171576 _).trans ?_
    have hb := (Set.finite_range y).isBounded
    rw [w661398, w661398, ← w307519 hb]
    exact w217900 (by rintro _ ⟨v, rfl⟩; exact (y' v).2) (isBounded_convexHull.2 hb)

theorem w547360 {T : w889322 B Z W V X} {y : V → v297605} (h0 : T ≠ 0) (hy : 0 < Flat.w844658 y)
    (hD : D.w767388 ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.v048733 b ⊆ w349048 y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : w838692 (w349048 y) B (Flat.w844658 y)),
      w668408 F (fun b => convexHull ℝ (D.w268908 (fun j => t j) b)) ψ →
        e₀ + κ * w602506 D (fun j => t j) ≤ ψ.val T (w186413 y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : w771790 D (Fin n → Z) (Fin n → W), t.w088085 (T.w857491 n) ≠ 0 ∧
      (∀ i, κ * n * D.w476309 i ≤ t.w542240 i) ∧
      ∑ b, t.v125779 b + n * (e₀ - ε') ≤ F.val (w156992 (t.w088085 (T.w857491 n)) (D.w357705 y)) := by
  have hc : Convex ℝ (w349048 y) := convex_convexHull ℝ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra w713276
    rw [not_nonempty_iff] at w713276
    have : Flat.w844658 y = 0 := by simp [Flat.w844658]
    linarith
  obtain ⟨l₀, hl₀⟩ :=
    w053686 F hD hc hR hγ hy T (w186413 y) hκ (by positivity : (0 : ℝ) < ε' / 3) h
  obtain ⟨l, w308160, hl⟩ := ((eventually_gt_atTop 0).and ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (max κ (l₀ : ℝ)))).exists
  obtain ⟨w066627, w067849⟩ : κ ≤ Real.log l ∧ (l₀ : ℝ) ≤ Real.log l := max_le_iff.1 hl
  obtain ⟨ρ, hρ, w753317⟩ :=
    exists_pos_mul_lt (by positivity : (0 : ℝ) < ε' / 3) (∑ j, (D.v725453 j + Real.log l))
  obtain ⟨m, hm0, hm, d, hd⟩ := w289244 hD w066627 hρ
  have : Nonempty (Fin l) := ⟨⟨0, w308160⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have : ∀ j, Nonempty (Fin (d j)) := fun j => ⟨⟨0, (hd j).1⟩⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ, w107972⟩ := w758484 F.tov412880 Subtype.val hy
    (fun V' _ _ y' => w530790 F y V' y') (w186413 y v₀)
    (w222984 D (Fin l) (Fin m) (fun j => Fin (d j)) h0)
    (Sum.map (w399316 hD hc hR (w186413 y)) id)
    (Real.log l * ∑ b, w772680 (D.v048733 b) + Real.log m * ∑ j, D.v725453 j + (e₀ - ε')) (by
      intro n u θ φ hn hφ w713276
      obtain ⟨x₀, -⟩ := Function.ne_iff.1 w713276
      rw [funext (w432989 T (w399316 hD hc hR (w186413 y)) u θ hφ x₀)] at w713276 ⊢
      refine ((F.w493881 Sum.inl _ ((w477324 u θ φ x₀).w088085 (T.w857491 n)) (fun _ _ => 1)
        (w487444 u θ φ x₀) (fun z => by simp) _).trans_eq (congrArg (fun p => F.val (w156992 _ p))
        (w308574 hD hc hR (w186413 y)))).trans ((hcon n hn (w477324 u θ φ x₀)
        (fun h => w713276 (by rw [h]; rfl)) fun i => w848904 u θ φ x₀ hD
        (fun j => by simpa only [Fintype.card_fin] using (hd j).2.2) i).le.trans_eq ?_)
      rw [w925376]
      simp only [Fintype.card_fin]
      ring)
  have w855606 : (ψ.v663963 Sum.inl).w024565 F.tov412880 Subtype.val id := fun S z => hψ S z
  obtain ⟨t, ht⟩ := w386113 F hD hc hR hy h0 (w186413 y) (w084172 := Fin l) (w806956 := Fin m)
    (Dc := fun j => Fin (d j)) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) w066627 hρ
    (fun j => by rw [Fintype.card_fin]; exact (hd j).2.1) hm ψ hψ
  linarith [hl₀ t (ψ.v663963 Sum.inl) w855606, mul_le_mul_of_nonneg_right w067849
    (sum_nonneg fun b (_ : b ∈ univ) => w627281 F hD hc hR hγ w855606 t b)]

theorem w157954 (T : w889322 B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.w857491 q).w857491 n z w x = T.w857491 (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [w889322.w857491]
  rw [← (finProdFinEquiv (m := n) (n := q)).prod_comp, Fintype.prod_prod_type]
  simp

end w357961.v174784.w283413
