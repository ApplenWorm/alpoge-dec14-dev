module

public import P.M69870
public import P.M03355
public import P.M04606
public import P.M09271
public import P.M44414
public import P.M49789
public import P.M37273

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D)
  {n : ℕ} {T w139207 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))


private theorem w787833 {k w139207 T φ w407988 w219439 nu w851664 lo : ℝ} (hk : 3 ≤ k) (w536209 : 0 ≤ w139207) (hT : 1 ≤ T) (hφ : 0 ≤ φ)
    (w785565 : w407988 ≤ 4 * w139207 * T * φ) (w186177 : 0 ≤ w219439) (w285842 : w219439 ≤ w139207 * T) (w948946 : 0 ≤ nu)
    (w247376 : nu ≤ 2 * w139207 * T) (w971163 : 0 ≤ lo) (hlo : lo ≤ w139207) (w152520 : 0 ≤ w851664) (hH : w851664 ≤ T ^ 2) :
    (k * w407988) * (k * (2 * w219439)) + ((k + 1) * w407988) * ((k + 1) * (2 * (w219439 + nu))) + lo ^ 2 * w851664 + 20 * w139207 ^ 2 * T ≤
      10 ^ 4 * w139207 ^ 2 * T ^ 4 * (1 + k ^ 2 * φ) := by
  have w532320 : 0 ≤ k := by linarith
  have w404670 : 0 ≤ T := by linarith
  have w944431 : T ≤ T ^ 2 := by nlinarith
  have w714916 : T ^ 2 ≤ T ^ 4 := by nlinarith
  have e1 : (k * w407988) * (k * (2 * w219439)) ≤ (k * (4 * w139207 * T * φ)) * (k * (2 * (w139207 * T))) := by gcongr
  have e2 : ((k + 1) * w407988) * ((k + 1) * (2 * (w219439 + nu))) ≤
      ((k + 1) * (4 * w139207 * T * φ)) * ((k + 1) * (2 * (w139207 * T + 2 * w139207 * T))) := by gcongr
  have w694113 : lo ^ 2 * w851664 ≤ w139207 ^ 2 * T ^ 2 := by gcongr
  have w578897 : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  have hB : 0 ≤ w139207 ^ 2 * T ^ 2 * φ := by positivity
  have w033666 : ((k + 1) * (4 * w139207 * T * φ)) * ((k + 1) * (2 * (w139207 * T + 2 * w139207 * T))) =
      24 * (k + 1) ^ 2 * (w139207 ^ 2 * T ^ 2 * φ) := by ring
  have w574061 : (k * (4 * w139207 * T * φ)) * (k * (2 * (w139207 * T))) = 8 * k ^ 2 * (w139207 ^ 2 * T ^ 2 * φ) := by ring
  have w727708 : 24 * (k + 1) ^ 2 * (w139207 ^ 2 * T ^ 2 * φ) ≤ 96 * k ^ 2 * (w139207 ^ 2 * T ^ 2 * φ) := by nlinarith
  have w586233 : w139207 ^ 2 * T ^ 2 * φ ≤ w139207 ^ 2 * T ^ 4 * φ := by
    have : w139207 ^ 2 * φ * T ^ 2 ≤ w139207 ^ 2 * φ * T ^ 4 := mul_le_mul_of_nonneg_left w714916 (by positivity)
    linarith
  have w734877 : w139207 ^ 2 * T ≤ w139207 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left (w944431.trans w714916) (by positivity)
  have w089285 : w139207 ^ 2 * T ^ 2 ≤ w139207 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left w714916 (by positivity)
  have w053627 : 0 ≤ k ^ 2 := by positivity
  have w931234 : k ^ 2 * (w139207 ^ 2 * T ^ 2 * φ) ≤ k ^ 2 * (w139207 ^ 2 * T ^ 4 * φ) := mul_le_mul_of_nonneg_left w586233 w053627
  nlinarith

private theorem w571668 {p n M c₀ q : ℕ} [Fact p.Prime] [NeZero M] {T : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log p ≤ T) (hc₀ : (c₀ : ℝ) ≤ T) (hM : (M : ℝ) ≤ Real.exp T) (hq : (q : ℝ) ≤ Real.exp T) :
    Real.log ((p ^ n * (M * ((p ^ n) ^ c₀ * q)) : ℕ) : ℝ) ≤ (2 * T) ^ 2 := by
  have w404670 : 0 ≤ T := by linarith
  have w701380 : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp T → Real.log y ≤ T := fun y hy h => by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact w404670
    · exact (Real.log_le_iff_le_exp h0).2 h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w646646 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have w104236 := w701380 M w646646.le hM
  have hlq := w701380 _ (Nat.cast_nonneg _) hq
  have w800614 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have w998374 : 0 ≤ (n : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) w800614
  have w944431 : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
  have hc : (c₀ : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul hc₀ hn w998374 w404670
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · subst h0; simp only [mul_zero, Nat.cast_zero, Real.log_zero]; positivity
  · have w190203 : (0 : ℝ) < q := by exact_mod_cast h0
    push_cast
    rw [Real.log_mul (pow_pos hp0     _).ne' (mul_pos w646646 (mul_pos (pow_pos (pow_pos hp0 _) _) w190203)).ne',
      Real.log_mul w646646.ne' (mul_pos (pow_pos (pow_pos hp0 _) _) w190203).ne',
      Real.log_mul (pow_pos (pow_pos  hp0 _) _).ne' w190203.ne']
    simp only [Real.log_pow]
    linarith only [hc, w104236, hlq, hn, w944431, hT]

open Classical in
theorem w752502 (hW : w356041) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, w849085 n (b α)) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (w814082 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (w328243 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207)
    {τ : ℝ} (hτ : 0 ≤ τ) (w242877 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {w743383 w700772 : Type} [Fintype w743383] [Fintype w700772] (X : w131897 → ZMod M) (T₀ : w131897 → w743383) (T₁ : w131897 → w700772)
    (w029736 : w369767 fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (w796717 : (Fintype.card w743383 : ℝ) ≤ Real.exp T) (w882960 : (Fintype.card w700772 : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → w131897 → ℤ) (hV : V none = w136914 X)
    (w846249 : ∀ a, Loc (V (some (.inl a))) ∧ w704569 (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ w704569 (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod (p ^ n)) (hE : w098394 τ E V)
    (v' : ℤ) (hv' : ((v' : ZMod p) : OnePoint (ZMod p)) ∉ N)
    (w069565 : v780494 (fun ω => w136914 (v156606 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ w136914 X ω + v' * V (some (.inr j)) ω) ≤ τ) :
    let x := w839212 S n b E none (some (.inr j))
    ∀ r, w225675 (v812354 p N (w072395 x) r) ^ 2 + 2 * N.card * lo * (Cone.v296260 p n (b none) +
        w659544 p n (fun a : σ₀ => b (some (.inl a)))) - w400455 w139207 T τ (Fintype.card (Option (σ₀ ⊕ σ₁))) N.card ≤
      w225675 (v812354 p (insert ((v' : ZMod p) : OnePoint (ZMod p)) N)
        (Function.update (w072395 x) ((v' : ZMod p) : OnePoint (ZMod p))
          (lo.toNNReal • w851296 W fun ω => (v156606 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) r) ^ 2 := by
  intro x r
  classical
  obtain ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, w286941, w384496, w281963, w886819, w399197, -, -, hf1, hf2⟩ :=
    w293930 j X T₀ T₁ w029736 V hV w846249 hV₁ E hE v' w069565
  set v : OnePoint (ZMod p) := ((v' : ZMod p) : OnePoint (ZMod p)) with w826706
  set L : w131897 → ZMod (p ^ n) := fun ω => E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω with hL
  set Z' := fun ω => (Z₂ ω, (fun a => E'' (some (.inl a)) ω), Z₀ ω) with hZ'
  have w713276 : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := (Option.some_ne_none _).symm
  have w974297 : v ∉ N := hv'
  have hF : w883580.Cone.w999350 (E'' none) (E'' (some (.inr j))) v L (E'' (some (.inr j))) := by
    refine ⟨!![1, (v' : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [v957874, Fin.sum_univ_two, L]
    · funext ω; simp [v957874, Fin.sum_univ_two]
    · rcases n with _ | n'
      · have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        rw [Subsingleton.elim (L ω) (w339665 (E'' none) (E'' (some (.inr j))) v ω), Units.val_one, one_mul]
      · rw [w790421, w790421, Units.val_one, one_mul]
        simp [L, w339665, v, map_add, map_mul, map_intCast, ZMod.natCast_val]
  have w741528 : Indep L Z' := by
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × w743383) × ((σ₁ → ZMod (p ^ n)) × w700772)) ≃
        (ZMod (p ^ n) × ((ZMod M × (σ₀ → ZMod (p ^ n)) × w743383) × (σ₁ → ZMod (p ^ n)) × w700772)) :=
      { toFun := fun w => (w.1.1, (w.1.2, w.2.1.1, w.2.1.2), w.2.2.1, w.2.2.2)
        invFun := fun w => ((w.1, w.2.1.1), (w.2.1.2.1, w.2.1.2.2), (w.2.2.1, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := w063112.w523873 w886819 e
    have h2 : w369767 (v908891 L fun ω => (Z' ω, (fun b' => E'' (some (.inr b')) ω), Z₁ ω)) := h1
    exact (w250976.1 h2).2.2.mono (w063112.w656511 _) fun ω ω' h => congrArg Prod.fst h
  have hA : ∀ α ∈ (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))),
      ∃ (Δ : Type) (w475426 : w131897 → Δ), Indep (E'' α) w475426 ∧ w704569 (v908891 L Z') (v908891 (E'' α) w475426) ∧
        w704569 (v908891 (E'' α) w475426) (v908891 L Z') := by
    intro α hα
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hα
    let sp := Equiv.piSplitAt a fun _ : σ₀ => ZMod (p ^ n)
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × w743383) × ((σ₁ → ZMod (p ^ n)) × w700772)) ≃
        (ZMod (p ^ n) × (ZMod (p ^ n) × ZMod M × w743383 × ({a' // a' ≠ a} → ZMod (p ^ n))) ×
          ((σ₁ → ZMod (p ^ n)) × w700772)) :=
      { toFun := fun w => ((sp w.2.1.1).1, (w.1.1, w.1.2, w.2.1.2, (sp w.2.1.1).2), w.2.2)
        invFun := fun y => ((y.2.1.1, y.2.1.2.1), (sp.symm (y.1, y.2.1.2.2.2), y.2.1.2.2.1), y.2.2)
        left_inv := fun w => by simp
        right_inv := fun y => by simp }
    have h1 := w063112.w523873 w886819 e
    refine ⟨_, fun ω => (L ω, Z₂ ω, Z₀ ω, fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω), ?_, ?_, ?_⟩
    · have h2 : w369767 (v908891 (E'' (some (.inl a))) fun ω =>
          ((L ω, Z₂ ω, Z₀ ω, fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω),
            (fun b' => E'' (some (.inr b')) ω), Z₁ ω)) := h1
      exact (w250976.1 h2).2.2.mono (w063112.w656511 _) fun ω ω' h => congrArg Prod.fst h
    · intro ω ω' h
      have h0 : E'' (some (.inl a)) ω = E'' (some (.inl a)) ω' := congrArg Prod.fst h
      have hL' : L ω = L ω' := congrArg (fun q => q.2.1) h
      have hz2 : Z₂ ω = Z₂ ω' := congrArg (fun q => q.2.2.1) h
      have w333658 : Z₀ ω = Z₀ ω' := congrArg (fun q => q.2.2.2.1) h
      have h4 : (fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω) = fun a' => E'' (some (.inl a'.1)) ω' :=
        congrArg (fun q => q.2.2.2.2) h
      refine Prod.ext hL' (Prod.ext hz2 (Prod.ext (funext fun a' => ?_) w333658))
      by_cases ha : a' = a
      · subst ha; exact h0
      · exact congrFun h4 ⟨a', ha⟩
    · intro ω ω' h
      have hL' : L ω = L ω' := congrArg Prod.fst h
      have hz2 : Z₂ ω = Z₂ ω' := congrArg (fun q => q.2.1) h
      have w076856 : (fun a => E'' (some (.inl a)) ω) = fun a => E'' (some (.inl a)) ω' :=
        congrArg (fun q => q.2.2.1) h
      have w333658 : Z₀ ω = Z₀ ω' := congrArg (fun q => q.2.2.2) h
      exact Prod.ext (congrFun w076856 a) (Prod.ext hL' (Prod.ext hz2 (Prod.ext w333658 (funext fun a' => congrFun w076856 a'.1))))
  have w886878 := w427848 S none (some (.inr j)) b N hW w713276 hb
    (fun m μ _ => hint m μ) (fun m μ _ => by
      by_cases hd : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
      · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 hd))
      · exact Or.inr (w328243 m μ hd).2) w814082 hk E'' w281963 w974297 hF w741528
    (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))) (by simp) (by simp) hA lo.toNNReal r
  set c : ℕ := Fintype.card (Option (σ₀ ⊕ σ₁)) with hc
  set x'' := w839212 S n b E'' none (some (.inr j)) with hx''
  have w354103 : 0 ≤ w139207 := le_trans (NNReal.coe_nonneg _) (w536209 none 0 0)
  have w404670 : 0 ≤ T := by linarith
  have w800614 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have w998374 : 0 ≤ (n : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) w800614
  have w303944 : ((w139207.toNNReal : ℝ≥0) : ℝ) = w139207 := Real.coe_toNNReal _ w354103
  have w041845 : ∀ α, ∀ μ ∈ w357961.w560388.v383305 p, b α 0 μ ≤ w139207.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, w303944]; exact w536209 α 0 μ
  have hε0 : (0 : ℝ) ≤ 8 * c * τ := by positivity
  set w407988 : ℝ := 4 * (w139207.toNNReal : ℝ) * (√(c : ℝ) * w176568 (8 * c * τ) (n * Real.log p)) with w785565
  set w219439 : ℝ := (w139207.toNNReal : ℝ) * √((c : ℝ) * n * Real.log p) with w285842
  have w102636 : 0 ≤ w407988 := by rw [w785565, w176568]; positivity
  have w186177 : 0 ≤ w219439 := by rw [w285842]; positivity
  have hdist : ∀ w, dist (w072395 x w) (w072395 x'' w) ≤ w407988 := by
    intro w
    rcases w with _ | s
    · show dist (0 : W.M.F) 0 ≤ w407988
      simpa using w102636
    · exact w125577 S b hb w041845 w713276 hE.1 w281963 hε0 w242877 w399197 (s.val : ℤ)
  have w254702 : ∀ {F : Option (σ₀ ⊕ σ₁) → w131897 → ZMod (p ^ n)}, (w369767 fun ω α => F α ω) →
      ∀ w, w225675 (w072395 (w839212 S n b F none (some (.inr j))) w) ≤ w219439 := by
    intro F hF w
    rcases w with _ | s
    · show w225675 (0 : W.M.F) ≤ w219439
      simpa [w225675] using w186177
    · exact w883580.Cone.w555798 S hb w041845 (w259887 w713276 hF _)
  have hsum : ∀ (s : Finset (OnePoint (ZMod p))) (f : OnePoint (ZMod p) → ℝ) (B : ℝ), (∀ w, f w ≤ B) →
      ∑ w ∈ s, f w ≤ s.card * B := fun s f B h => by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul s f B fun w _ => h w
  have h1 : w225675 (v812354 p N (w072395 x) r) ^ 2 ≤
      w225675 (v812354 p N (w072395 x'') r) ^ 2 + ((N.card : ℝ) * w407988) * ((N.card : ℝ) * (2 * w219439)) := by
    have e := w488301 N (w072395 x) (w072395 x'') r
    have s1 := hsum N _ w407988 hdist
    have s2 := hsum N (fun w => w225675 (w072395 x w) + w225675 (w072395 x'' w)) (2 * w219439) fun w => by
      have := w254702 hE.1 w; have := w254702 w281963 w; linarith
    have w624511 : (∑ w ∈ N, dist (w072395 x w) (w072395 x'' w)) * ∑ w ∈ N, (w225675 (w072395 x w) + w225675 (w072395 x'' w))
        ≤ ((N.card : ℝ) * w407988) * ((N.card : ℝ) * (2 * w219439)) :=
      mul_le_mul s1 s2 (Finset.sum_nonneg fun w _ => add_nonneg dist_nonneg dist_nonneg) (by positivity)
    linarith
  set u : W.M.F := lo.toNNReal • w851296 W (v908891 L Z') with hu
  have h2 : w225675 (v812354 p (insert v N) (Function.update (w072395 x'') v u) r) ^ 2 ≤
      w225675 (v812354 p (insert v N) (Function.update (w072395 x) v u) r) ^ 2 +
        (((N.card : ℝ) + 1) * w407988) * (((N.card : ℝ) + 1) * (2 * (w219439 + w225675 u))) := by
    have e := w488301 (insert v N) (Function.update (w072395 x'') v u)
      (Function.update (w072395 x) v u) r
    have hcard : ((insert v N).card : ℝ) = N.card + 1 := by
      rw [Finset.card_insert_of_notMem w974297]; push_cast; ring
    have hu0 : 0 ≤ w225675 u := dist_nonneg
    have s1 := hsum (insert v N) (fun w => dist (Function.update (w072395 x'') v u w)
      (Function.update (w072395 x) v u w)) w407988 fun w => by
        by_cases hw : w = v
        · subst hw; simp [w102636]
        · simp only [Function.update_of_ne hw]; rw [dist_comm]; exact hdist w
    have s2 := hsum (insert v N) (fun w => w225675 (Function.update (w072395 x'') v u w) +
      w225675 (Function.update (w072395 x) v u w)) (2 * (w219439 + w225675 u)) fun w => by
        by_cases hw : w = v
        · subst hw; simp only [Function.update_self]; linarith
        · simp only [Function.update_of_ne hw]; have := w254702 hE.1 w; have := w254702 w281963 w; linarith
    rw [hcard] at s1 s2
    have w624511 := mul_le_mul s1 s2 (Finset.sum_nonneg fun w _ => add_nonneg dist_nonneg dist_nonneg) (by positivity)
    linarith
  have w168011 : Loc X := by
    have := w029736.1.comp fun q : ZMod M × w743383 × w700772 => q.1
    exact this
  have w038540 : Loc T₀ := w029736.1.comp fun q : ZMod M × w743383 × w700772 => q.2.1
  have w464652 : Loc (v908891 (v156606 X fun ω => v' * V (some (.inr j)) ω) T₀) := by
    have hl := (Loc.v908891 (Loc.v908891 w168011 (hV₁ j).1) w038540).comp
      fun q : (ZMod M × ℤ) × w743383 => (q.1.1 + ((v' * q.1.2 : ℤ) : ZMod M), q.2)
    convert hl using 1
    funext ω
    simp [v908891, v156606, Function.comp]
  set w048350 := fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω) with w051239
  have w599816 : w369767 (fun ω => (R₂ ω, R₀ ω)) := by
    have h := w063112.w523873 w286941 (Equiv.prodAssoc _ _ _).symm
    exact (w250976.1 (show w369767 (v908891 (fun ω => (R₂ ω, R₀ ω)) R₁) from h)).1
  have w911876 : Indep w048350 (fun ω => (R₂ ω, R₀ ω)) := w384496.mono (w063112.w656511 _) fun ω ω' h => by
    have a1 : R₂ ω = R₂ ω' := congrArg Prod.fst h
    have a2 : R₀ ω = R₀ ω' := congrArg (fun q => q.2.1) h
    exact Prod.ext a1 a2
  have w478534 : w704569 (fun ω α => E α ω) w048350 := fun ω ω' h => congrArg Prod.fst h
  have w658307 : w704569 (v908891 (v156606 X fun ω => v' * V (some (.inr j)) ω) T₀) w048350 := by
    intro ω ω' h
    have hX : X ω = X ω' := congrArg (fun q => q.2.1) h
    have h0 : T₀ ω = T₀ ω' := congrArg (fun q => q.2.2.1) h
    have h1 : T₁ ω = T₁ ω' := congrArg (fun q => q.2.2.2) h
    have w026434 : V (some (.inr j)) ω = V (some (.inr j)) ω' := (hV₁ j).2 ω ω' h1
    simp only [v908891, v156606, hX, h0, w026434]
  have w707145 : w851296 W (v908891 L Z') = w851296 W (v908891 (v908891 (v156606 X fun ω => v' * V (some (.inr j)) ω) T₀)
      (fun ω => (R₂ ω, R₀ ω))) := by
    refine w572385.w148087 (fun ω ω' h => hf1 ω ω' ?_) (fun ω ω' h => ?_)
    · have a1 := congrArg (fun q => q.1.1) h
      have a2 := congrArg (fun q => q.1.2) h
      have a3 := congrArg (fun q => q.2.1) h
      have w560602 := congrArg (fun q => q.2.2) h
      exact Prod.ext a1 (Prod.ext a3 (Prod.ext a2 w560602))
    · have e := hf2 ω ω' h
      have a1 := congrArg (fun q => q.1) e
      have a2 := congrArg (fun q => q.2.1) e
      have a3 := congrArg (fun q => q.2.2.1) e
      have w560602 := congrArg (fun q => q.2.2.2) e
      exact Prod.ext (Prod.ext a1 a3) (Prod.ext a2 w560602)
  have hcomp : w225675 (v812354 p (insert v N) (Function.update (w072395 x) v u) r) ^ 2 =
      w225675 (v812354 p (insert v N) (Function.update (w072395 x) v
        (lo.toNNReal • w851296 W fun ω => (v156606 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) r) ^ 2 +
        ((lo.toNNReal : ℝ≥0) : ℝ) ^ 2 * H (fun ω => (R₂ ω, R₀ ω)) := by
    rw [hu, w707145]
    exact w572385.w217803 S j b N w974297 hb hE.1 w464652 w599816 w911876 w478534 w658307 lo.toNNReal r
  have ht : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hlo.le
  have w162088 := w572385.w831547 (N := N) (hb none) (hb (some (.inr j))) hT hn (w536209 none) hint hk
    w328243 hlo hlh hhi
  have hsA : ∑ α ∈ (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))), Cone.v296260 p n (b α) =
      w659544 p n (fun a : σ₀ => b (some (.inl a))) := by
    rw [Finset.sum_image (fun a _ a' _ h => by simpa using h)]
    rfl
  rw [hsA] at w886878
  have w701380 : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp T → Real.log y ≤ T := fun y hy h => by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact w404670
    · exact (Real.log_le_iff_le_exp h0).2 h
  have w039680 : (1 + Fintype.card σ₀ : ℝ) ≤ c := by
    rw [hc, Fintype.card_option, Fintype.card_sum]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₁) : (0:ℝ) ≤ _)]
  have w645331 : (Fintype.card σ₀ : ℝ) ≤ T := by linarith
  have w921091 : H (fun ω => (R₂ ω, R₀ ω)) ≤ T ^ 2 := by
    have e : H (fun ω => (R₂ ω, R₀ ω)) = (1 + Fintype.card σ₀ : ℝ) * (n * Real.log p) := by
      rw [w369767.H w599816, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_succ']
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      ring
    have : (1 + Fintype.card σ₀ : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul (w039680.trans hcard) hn w998374 w404670
    rw [e, _root_.sq]
    exact this
  have w235157 : 0 ≤ H (fun ω => (R₂ ω, R₀ ω)) := by
    rw [w369767.H w599816]; exact Real.log_natCast_nonneg _
  have w701955 : w369767 (v908891 L Z') := by
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × w743383) × ((σ₁ → ZMod (p ^ n)) × w700772)) ≃
        ((ZMod (p ^ n) × ZMod M × (σ₀ → ZMod (p ^ n)) × w743383) × ((σ₁ → ZMod (p ^ n)) × w700772)) :=
      { toFun := fun w => ((w.1.1, w.1.2, w.2.1.1, w.2.1.2), w.2.2)
        invFun := fun w => ((w.1.1, w.1.2.1), (w.1.2.2.1, w.1.2.2.2), w.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := w063112.w523873 w886819 e
    exact (w250976.1 (show w369767 (v908891 (v908891 L Z') fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω))
      from h)).1
  have w368621 : w225675 (w851296 W (v908891 L Z')) ^ 2 ≤ (2 * T) ^ 2 := by
    rw [w761826 w701955.1, w369767.H w701955, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      ZMod.card, ZMod.card]
    exact w571668 hT hn w645331 hM w796717
  have w247376 : w225675 u ≤ 2 * w139207 * T := by
    have hF0 : 0 ≤ w225675 (w851296 W (v908891 L Z')) := dist_nonneg
    have w203289 : w225675 (w851296 W (v908891 L Z')) ≤ 2 * T := (pow_le_pow_iff_left₀ hF0 (by linarith) two_ne_zero).1 w368621
    rw [hu, w903466.w889675, ht]
    have := mul_le_mul (hlh.trans hhi) w203289 hF0 w354103
    linarith only [this]
  have w018247 : 0 ≤ w176568 (8 * c * τ) (3 * T ^ 2) := Real.sqrt_nonneg _
  have w890153 : √(c : ℝ) ≤ T := by
    calc √(c : ℝ) ≤ √(T ^ 2) := Real.sqrt_le_sqrt (hcard.trans (le_self_pow₀ hT two_ne_zero))
      _ = T := Real.sqrt_sq w404670
  have w472331 : w176568 (8 * c * τ) (n * Real.log p) ≤ w176568 (8 * c * τ) (3 * T ^ 2) := by
    unfold w176568
    have w944431 : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
    have w517172 : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by linarith only [hn, w944431, hT]
    have w376869 := mul_le_mul_of_nonneg_left w517172 hε0
    exact Real.sqrt_le_sqrt (by linarith only [w376869])
  have w308630 : w407988 ≤ 4 * w139207 * T * w176568 (8 * c * τ) (3 * T ^ 2) := by
    rw [w785565, w303944]
    have : √(c : ℝ) * w176568 (8 * c * τ) (n * Real.log p) ≤ T * w176568 (8 * c * τ) (3 * T ^ 2) :=
      mul_le_mul w890153 w472331 (Real.sqrt_nonneg _) w404670
    have h4 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * w139207)
    linarith only [h4]
  have w703387 : w219439 ≤ w139207 * T := by
    rw [w285842, w303944]
    have hs : √((c : ℝ) * n * Real.log p) ≤ T := by
      calc √((c : ℝ) * n * Real.log p) ≤ √(T ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have : (c : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul hcard hn w998374 w404670
            rw [_root_.sq]
            linarith only [this]
        _ = T := Real.sqrt_sq w404670
    exact mul_le_mul_of_nonneg_left hs w354103
  have w725415 := w787833 (k := (N.card : ℝ)) (nu := w225675 u) (by exact_mod_cast hk) w354103 hT w018247 w308630 w186177 w703387 dist_nonneg w247376
    hlo.le (hlh.trans hhi) w235157 w921091
  rw [ht] at w886878 w162088 hcomp
  unfold w400455
  clear * - w886878 w162088 h1 h2 hcomp w725415
  linarith only [w886878, w162088, h1, h2, hcomp, w725415]

end w883580
