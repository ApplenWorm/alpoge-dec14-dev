module
public import P.M00728
public import P.M58020
public import P.M76217
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755
open w351061 Module w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828 w439130.V.w214750.v131027 w439130.V.v651840
open w439130.V.w564828.w501200.v349236 (w371258 w001858 w027745 w175385)
open w439130.v262029.w374723.w374404 (v939105 v855644)

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 h hb, hz⟩

private theorem w666759 {X : w289150} {g g' : ℕ} (h : g ≤ g') (hX : X.v074912 g) : X.v074912 g' where
  indep := hX.indep
  base := hX.base
  top := hX.top
  card_le := hX.card_le.trans h
  size := ⟨fun j => w968506 h (hX.size.1 j), fun l => w968506 h (hX.size.2.1 l),
    fun i => w968506 h (hX.size.2.2 i)⟩

private theorem w522612 {X : w289150} {g g' : ℕ} {κ : Type} {u : κ → Derivation ℚ X.K X.K}
    (h : g ≤ g') (hu : X.w026923 g u) : X.w026923 g' u :=
  ⟨hu.1, hu.2.1, fun a i => w968506 h (hu.2.2 a i)⟩

private theorem w730633 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w594278 {X : w289150} {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.w131981 g e J) : X.w131981 g' e' J := by
  obtain ⟨hS, hT, w285604, w319278⟩ := hX
  have w513829 : 0 ≤ J := le_trans (Nat.cast_nonneg _) w285604.1
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have w681963 : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨w666759 hg hS, ⟨fun l => ?_, fun i => ?_⟩, ⟨?_, fun k => ?_⟩,
    fun f hf => w319278 f (w968506 he hf)⟩
  · exact (hT.1 l).trans (mul_le_mul_of_nonneg_right hg' w513829)
  · exact (hT.2 i).trans (mul_le_mul_of_nonneg_right hg' w513829)
  · exact le_trans w681963 w285604.1
  · exact le_trans (mul_le_mul_of_nonneg_right w681963 (w730633 _)) (w285604.2 k)

private def w328027 (X : w289150) {g : ℕ} (hX : X.v074912 g) : w198150 where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX.indep

private theorem w904605 {G : ℕ → ℕ} (hG : w767388 G) (w727006 : v074912.v602443 G) (w107538 : w857359 G)
    {X : w289150} {g n : ℕ} (hX : X.v074912 g) (u : Fin n → Derivation ℚ X.K X.K) (hu : X.w026923 g u)
    (f : Fin n → X.K) (hn : n ≤ g) (hf : ∀ i, w854558 g X.y (f i)) :
    w854558 (G (G (G g))) X.y (w693344 u f) := by
  obtain ⟨-, w197245, -⟩ := w107538 X g (Fin n) u hX hu
  have hmul := w727006.1 (w328027 X hX)
  have hentry : ∀ a i, w854558 (G (G g)) X.y (u a (f i) / f i) := by
    intro a i
    have h1 : w854558 (G g) X.y (u a (f i)) := w197245 a (f i) (hf i)
    have h2 : w854558 (G g) X.y (f i)⁻¹ := (hmul g (f i) (f i) (hf i) (hf i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (hmul (G g) (u a (f i)) (f i)⁻¹ h1 h2).2.1
  have hcard : Fintype.card (Fin n) ≤ G (G g) := by
    rw [Fintype.card_fin]
    exact hn.trans (hG.w016201 2 g)
  exact (w727006.2.1 (w328027 X hX) (G (G g)) (Fin n)).2 (Matrix.of fun a i => u a (f i) / f i) hcard
    fun a i => hentry a i

private theorem w129896 {X : w289150} {g g' : ℕ} {Φ : Finset X.K} (h : g ≤ g')
    (hΦ : X.w302273 g Φ) :
    X.w302273 g' Φ :=
  ⟨⟨hΦ.1.1.trans h, fun x hx => w968506 h (hΦ.1.2 x hx)⟩, hΦ.2.1, hΦ.2.2⟩

private theorem w105038 {G : ℕ → ℕ} (w727006 : v074912.v602443 G) (X : w289150) {g : ℕ} (hX : X.v074912 g) :
    X.w026923 (G g) X.D := by
  refine ⟨X.vertical, ?_, fun a i => ?_⟩
  · rw [linearIndependent_iff']
    intro s c hc j hj
    have key : ∀ u : Finset (Fin X.s),
        (∑ i ∈ u, c i • X.D i) (X.T j) = ∑ i ∈ u, c i * X.D i (X.T j) := by
      intro u
      refine Finset.induction_on u (by simp) ?_
      intro a u ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
        Derivation.smul_apply, smul_eq_mul]
    have h := key s
    rw [hc, Finset.sum_eq_single j] at h
    · simpa [X.dual] using h.symm
    · intro i _ hij
      simp [X.dual, hij]
    · intro hjs
      exact absurd hj hjs
  · have hT := hX.size.2.2 i
    have hc := (w727006.1 (w328027 X hX) g (X.T i) (X.T i) hT hT).2.2.2.2.2
    rw [X.dual]
    split_ifs
    · have h1 := hc 1 (by simpa using Nat.one_le_two_pow)
      simp only [Int.cast_one] at h1
      exact h1
    · have h0 := hc 0 (by simp)
      simp only [Int.cast_zero] at h0
      exact h0

private theorem w565169 {K : Type} [Field K] {z : v294081 K ℚ} {w : Option Nat.Primes}
    {x : K} (hx : 0 < w440787 w (z.val x)) : x ∈ z.A ∧ x ≠ 0 := by
  have h0 : w440787 w (0 : ℚ) = 0 := by
    rw [← w175385]
    exact map_zero _
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [w439130.v262029.w374723.w374404.w008794 z h, h0] at hx
    exact lt_irrefl 0 hx
  · rintro rfl
    rw [w439130.v262029.w374723.w374404.v767216 z, h0] at hx
    exact lt_irrefl 0 hx

private theorem w810136 {w523197 w708172 w778189 a w128421 c w396367 : ℝ} (hc : w523197 = c) (hcpos : 0 < c) (hΔ : 0 < w778189)
    (hd : 0 < w396367) (ha : 0 ≤ a) (hb : 0 ≤ w128421) (hR : a * w128421 = w778189 * c * w396367) (hle : w128421 ≤ w708172) :
    Real.log w523197 + Real.log w778189 ≤ Real.log w708172 + Real.log a - Real.log w396367 := by
  subst hc
  have hpos : 0 < a * w128421 := by rw [hR]; positivity
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => by
    rw [← h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hb' : 0 < w128421 := lt_of_le_of_ne hb fun h => by
    rw [← h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have h1 := congrArg Real.log hR
  rw [Real.log_mul ha'.ne' hb'.ne', Real.log_mul (by positivity) hd.ne',
    Real.log_mul hΔ.ne' hcpos.ne'] at h1
  have h2 := Real.log_le_log hb' hle
  linarith

theorem w680300 : w908092 := by
  classical
  intro G G' hGG' w727006 values w107538 volume w543663 split w151690 X E Φ b r g t D v J w262821 hΦ w751357 ht
    w911093 hD w708459 w974677 hvt
  have hG : w767388 G := hGG'.1
  have hle : ∀ k ≤ 99, G^[k] g ≤ G' g := fun k hk => (hG.w324033 hk le_rfl).trans (hGG'.2 g)
  have hX : X.v074912 g := w262821.1
  have w839725 : g ≤ G g := hG.w016201 1 g
  have hg2 : g ≤ G (G g) := hG.w016201 2 g
  have w794042 : X.w131981 (G g) (G (G g)) J := w594278 w839725 (hle 2 (by norm_num)) w262821
  have hs : X.s ≤ g := (Nat.le_add_left _ _).trans hX.card_le
  have hb : b ≤ g := by omega
  have hr : r ≤ g := by omega
  obtain ⟨Δ, hΔ, w103094, hsplit⟩ := split X b r g t D v hX w751357 hD w708459 w974677 hvt
  have w647932 : X.z.val Δ ≠ 0 := ((values X (G g) J).2 w794042 Δ w103094).1 hΔ
  refine ⟨X.z.val Δ, w647932, fun w => ?_⟩
  have w533180 : X.w302273 (G g) Φ := w129896 w839725 hΦ
  obtain ⟨w245303, -⟩ := volume X E Φ (G g) (Fin X.s) X.D J w794042 w533180 (w105038 w727006 X hX)
  obtain ⟨w402999, ⟨f, hf, hfne, w162464⟩, -⟩ := w245303 w
  obtain ⟨w295976, -⟩ := volume X E Φ (G g) (Fin r) v J w794042 w533180 (w522612 w839725 w974677)
  obtain ⟨-, -, w378092⟩ := w295976 w
  have w431586 : ∀ k, w854558 g X.y (f k) := fun k => hΦ.1.2 _ (hf k).1
  obtain ⟨D', w335737, w062584⟩ := (w543663 X g hX).1 f w431586 hfne
  obtain ⟨τ, B, hτ, w110546, w877104⟩ := w151690 X (G g) b J f D' t w794042 w335737 w062584
    (fun i => w968506 w839725 (w431586 i)) ht (fun k => w968506 w839725 (w911093 k)) w
  have w819261 : 2 ≤ G (G g) := by have := hG.w188650 (G g); omega
  have w750472 : (0 : ℝ) < G (G g) := by exact_mod_cast (show 0 < G (G g) by omega)
  have w372449 : 0 < w440787 w (X.z.val (w693344 (D' ∘ B) τ)) := by
    rcases (w371258 w (X.z.val (w693344 (D' ∘ B) τ))).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at w110546
      norm_num at w110546
  have hdmem := w565169 w372449
  have hcpos : 0 < w440787 w (X.z.val (w693344 X.D f)) := w162464 ▸ w402999
  have w395796 := w565169 hcpos
  have w877092 : Function.Injective B := by
    intro a a' w824370
    by_contra w713276
    apply hdmem.2
    unfold w693344
    exact Matrix.det_zero_of_row_eq w713276
      (funext fun k => by simp only [Matrix.of_apply, Function.comp_apply, w824370])
  obtain ⟨B', hB'⟩ := hsplit f D' w335737 B w877092
  have w759487 := hB' τ (fun a => (hτ a).1)
  have w512329 : w693344 D τ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_pow two_ne_zero] at w759487
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hΔ hfne) hdmem.2) w759487.symm
  have w859561 : w854558 (G (G (G (G (G g))))) X.y (w693344 D τ) :=
    w904605 hG w727006 w107538 (w666759 hg2 hX) D (w522612 hg2 w708459) τ (hb.trans hg2)
      fun k => (hτ k).2
  have w734959 : w854558 (G (G (G g))) X.y (w693344 v (f ∘ B')) :=
    w904605 hG w727006 w107538 hX v w974677 (f ∘ B') hr fun k => w431586 (B' k)
  have w645884 : w693344 D τ ∈ X.z.A := w262821.2.2.2 _ (w968506 (hle 5 (by norm_num)) w859561)
  have w598188 : w693344 v (f ∘ B') ∈ X.z.A :=
    w262821.2.2.2 _ (w968506 (hle 3 (by norm_num)) w734959)
  have w541608 : Δ ∈ X.z.A := w262821.2.2.2 _ (w968506 (hle 1 (by norm_num)) w103094)
  have w107972 := congrArg X.z.val w759487
  have w072802 := X.z.A.mul_mem w541608 w395796.1
  rw [v855644 X.z (X.z.A.mul_mem w645884 w598188), v855644 X.z (X.z.A.mul_mem w072802 hdmem.1),
    v939105 X.z w645884 w598188, v939105 X.z w072802 hdmem.1, v939105 X.z w541608 w395796.1] at w107972
  have hR := congrArg (w027745 w) w107972
  simp only [map_pow, map_mul, w175385] at hR
  have hR' := (sq_eq_sq₀ (mul_nonneg (w371258 _ _) (w371258 _ _))
    (mul_nonneg (mul_nonneg (w371258 _ _) (w371258 _ _)) (w371258 _ _))).1 hR
  have w853198 : 0 < w440787 w (X.z.val Δ) := by simpa using (w027745 w).pos w647932
  have w137697 := w810136 w162464 hcpos w853198 w372449 (w371258 _ _) (w371258 _ _) hR'
    (w378092 (f ∘ B') fun k => hf (B' k))
  refine ⟨τ, w512329, fun k => ⟨(hτ k).1, w968506 (hle 2 (by norm_num)) (hτ k).2⟩, ?_⟩
  have w714531 : -Real.log (w440787 w (X.z.val (w693344 (D' ∘ B) τ))) ≤ Real.log (G (G g) : ℝ) := by
    have h := Real.log_nonneg w110546
    rw [Real.log_mul w750472.ne' w372449.ne'] at h
    linarith
  have w991859 : Real.log (G (G g) : ℝ) ≤ G (G g) :=
    (Real.log_le_sub_one_of_pos w750472).trans (by linarith)
  have w623594 : (G (G g) : ℝ) + G (G g) ≤ G' g := by
    exact_mod_cast (hG.v707039 (i := 2) (b := g) le_rfl le_rfl).trans (hle 3 (by norm_num))
  unfold w707301
  rcases w with _ | q
  · simp only [Option.elim]
    linarith
  · simp only [Option.elim]
    have w094685 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hI : (if ∃ k, w440787 (some q) (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0) ≤
        Real.log (q : ℕ) := by
      split_ifs <;> linarith
    have w076856 : 0 ≤ (if q ∈ E then Real.log (q : ℕ) else 0) := by split_ifs <;> linarith
    have w736210 : 0 ≤ (if (q : ℕ) ≤ G' g then (G' g : ℝ) else 0) := by split_ifs <;> positivity
    by_cases hqs : (q : ℕ) ≤ G (G g)
    · simp only [hqs.trans (hle 2 (by norm_num)), ↓reduceIte]
      have : Real.log (q : ℕ) ≤ Real.log (G (G g) : ℝ) :=
        Real.log_le_log (by exact_mod_cast q.2.pos) (by exact_mod_cast hqs)
      linarith
    · obtain ⟨w605253, hunit⟩ := w877104 q rfl (by omega)
      have w760782 : 0 ≤ Real.log (w440787 (some q) (X.z.val (w693344 (D' ∘ B) τ))) := Real.log_nonneg w605253
      by_cases w880555 : q ∈ E
      · have : (if q ∈ E then Real.log (q : ℕ) else 0) = Real.log (q : ℕ) := by simp [w880555]
        linarith
      · have hfu : ∀ i, w440787 (some q) (X.z.val (f i)) = 1 := fun i => (hf i).2 q rfl w880555
        rcases hunit hfu with h | h
        · have h' := Real.log_le_log (by exact_mod_cast q.2.pos) (w001858 h)
          linarith
        · have : (if ∃ k, w440787 (some q) (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0) = 0 :=
            by simp [h]
          linarith

end w439130.V.w214750.w772755
