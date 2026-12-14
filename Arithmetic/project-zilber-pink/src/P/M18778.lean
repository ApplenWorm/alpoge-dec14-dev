import P.M81660
import P.M38827
import P.M58449

set_option autoImplicit false
noncomputable section
namespace w581521.w624951.P
open Matrix Complex MvPolynomial w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.H w581521.N.w334136 w810138.w250134
open w581521.w234091 (v778588 SL w563233 w023450)
open w581521.w234091.w801962 (w047497)
open w581521.v783488 (w122178)
open w581521.v783488.w505966 (w683382 w686464)
open w810138.F (w340002 v343061)

theorem w770556 {σ : Type} {P : MvPolynomial σ ℂ} {v : σ → ℂ} (h : ∀ ν, w123946 (P.coeff ν)) (h' : ∀ i, w123946 (v i)) : w123946 (aeval v P) := by
  rw [aeval_def, eval₂_eq]
  exact w556295.1 (sum_mem fun ν _ => mul_mem (w556295.2 (h ν)) (prod_mem fun i _ => _root_.pow_mem (w556295.2 (h' i)) _))
theorem w442056 {n : ℕ} {J W T : w427199 n ℂ} (j : ∀ a b, w123946 (J a b)) (w : ∀ a b, w123946 (W a b)) (d : W.det ≠ 0) (e : J * W = W * T) :
    w123946 W.det ∧ ∀ a b, w123946 (T a b) := by
  obtain ⟨J, rfl⟩ : ∃ J₀, w340002.subtype.mapMatrix J₀ = J := ⟨of fun a b => ⟨_, w556295.2 (j a b)⟩, rfl⟩
  obtain ⟨W, rfl⟩ : ∃ W₀, w340002.subtype.mapMatrix W₀ = W := ⟨of fun a b => ⟨_, w556295.2 (w a b)⟩, rfl⟩
  have := congrArg (adjugate (w340002.subtype.mapMatrix W) * ·) e
  simp only [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul] at this
  rw [← RingHom.map_adjugate, ← map_mul, ← map_mul] at this
  rw [← RingHom.map_det] at this d ⊢
  exact ⟨w556295.1 W.det.2, fun a b => w556295.1 ((eq_div_of_mul_eq d ((mul_comm _ _).trans (congrFun₂ this a b).symm)).symm ▸
    div_mem (Subtype.prop _) W.det.2)⟩
theorem w146188 : ∃ l : ℂ →+ ℂ, l 1 = 1 ∧ ∀ x, w123946 (l x) ∧ ∀ a, w123946 a → l (a * x) = a * l x := by
  obtain ⟨l, hl⟩ := (LinearMap.toSpanSingleton w340002 ℂ 1).exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton w340002 one_ne_zero)
  exact ⟨w340002.subtype.toAddMonoidHom.comp l.toAddMonoidHom, congrArg Subtype.val (by simpa using LinearMap.congr_fun hl 1 : l 1 = 1),
    fun x => ⟨w556295.1 (l x).2, fun a h => congrArg Subtype.val (l.map_smul ⟨a, w556295.2 h⟩ x)⟩⟩
theorem w399383 {N : ℕ} (Λ : Fin N → ℂ) : w683382 1 0 (diagonal Λ) = diagonal (Fin.cons 1 Λ) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [w683382, diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

variable {D : w063846} {C : D.v410370} (c : w122178 D) {k : ℕ} {α : w427199 D.n ℚ} {y : w295602 D.n ℝ} {ζ z : ℂ}
theorem w006465 (hy : y ∈ D.X) : ∃ m : ℕ, 0 < m ∧ ∀ (K : w870640) q g, 0 < q → w802580 D q g → v481252 D g y = y → ∀ i j, w224615 K (q * m) (g i j) := by
  obtain ⟨s, s0, hs⟩ := v783488.w309628.w201113 (v286093.w716345 hy)
  obtain ⟨m, hm⟩ := Finite.exists_le fun j => ⌈Pi.single j 1 ⬝ᵥ D.w569409 y *ᵥ Pi.single j 1 / s⌉₊
  refine ⟨m + 1, m.succ_pos, fun K q g p a e i j => ⟨SubfieldClass.ratCast_mem K _, ?_, fun τ => ?_⟩⟩
  · obtain ⟨r, rfl⟩ := a.2 i j
    convert (w703345 (r * (m + 1))).mul (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (g i j).num)) using 1
    rw [eq_intCast, ← Rat.cast_intCast, ← Rat.mul_den_eq_num]
    push_cast; ring
  have b := (w425014 a.1).1
  have h1 := hs (w343542 g *ᵥ Pi.single j 1)
  have h2 := w713683 b y
  rw [show w343542 g *ᵥ y = y from e] at h2
  rw [h2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, mulVec_mulVec _ _ (w343542 g), nonsing_inv_mul _ b.1,
    one_mulVec, ← le_div_iff₀' s0] at h1
  have h3 := norm_le_pi_norm (w343542 g *ᵥ Pi.single j 1) i
  have h4 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 p
  rw [show (w343542 g *ᵥ Pi.single j 1) i = g i j from congrFun (mulVec_single_one _ j) i] at h3
  rw [map_ratCast, ← ofReal_ratCast, norm_real]
  push_cast
  nlinarith [Nat.ceil_le.1 (hm j), sq_nonneg (‖w343542 g *ᵥ Pi.single j 1‖ - 1), norm_nonneg (w343542 g *ᵥ Pi.single j 1), m.cast_nonneg (α := ℝ)]

variable {A : Type} [CommRing A] [Algebra ℂ A]
structure w213904 (y : w295602 D.n ℝ) (R : w580425 A c.N) (τ : w902096 D →ₐ[ℂ] A) (e : A) (B : Matrix (Fin D.n) (Fin c.N) ℂ)
    (G : Matrix (Fin c.N) (Fin D.n) ℂ) (ν : ℂ) : Prop where
  dom : IsDomain A
  loc : R.Loc
  gb : G * B = 1 ∧ B * G = D.pm y
  ne : R.ev e ≠ 0 ∧ ν ≠ 0
  ev : ∀ f, R.ev (τ f) = f.1 y ∧ (τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0)
  wr : ∀ k (f : Fin (c.N + 1) → w902096 D) (w : w902096 D), w.1 = v778588 c (fun i => (f i).1) →
    ν • (e ^ ((c.N + 1) * k + 1) * τ w) = (R.w874362 fun i => e ^ k * τ (f i)).det
  sub : ∀ g, D.v463352 D g → v481252 D g y = y → ∃ ψ, R.Sub ψ (G * v083616 g * B) ∧
    ∀ k (f f' : w902096 D), f'.1 = v728589 g k f.1 → e ^ k * τ f' = (G * v083616 g * B).det ^ k • ψ (e ^ k * τ f)
variable {c} {R : w580425 A c.N} {τ : w902096 D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : w213904 c y R τ e B G ν)
include X
theorem w213904.w910061 {P : w427199 c.N ℂ} (p : P.det ≠ 0) : w213904 c y (w910061 R P) τ e (B * P) (P⁻¹ * G) (P.det * ν) :=
  ⟨X.dom, X.loc, ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, X.gb.1, one_mul, nonsing_inv_mul _ p.isUnit],
    by rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ p.isUnit, X.gb.2]⟩, ⟨X.ne.1, mul_ne_zero p X.ne.2⟩, X.ev,
    fun k f w h => by rw [w062168, ← X.wr k f w h, mul_smul], fun g a b => by
      obtain ⟨ψ, s, t⟩ := X.sub g a b
      rw [show P⁻¹ * G * v083616 g * (B * P) = P⁻¹ * (G * v083616 g * B * P) by simp only [Matrix.mul_assoc], det_mul, det_mul,
        det_nonsing_inv, Ring.inverse_eq_inv, mul_comm _ P.det, inv_mul_cancel_left₀ p]
      exact ⟨ψ, w818952 s (mul_nonsing_inv_cancel_left _ _ p.isUnit).symm, t⟩⟩
theorem w213904.w731930 (a : D.v463352 D α) (b : v481252 D α y = y) : D.pm y * B = B ∧ v083616 α * B = B * (G * v083616 α * B) ∧ G * v083616 α * B * G = G * v083616 α := by
  have := w595873 (w425014 a).1 y
  rw [show w343542 α *ᵥ y = y from b, w243898] at this
  have e : D.pm y * B = B := by rw [← X.gb.2, Matrix.mul_assoc, X.gb.1, Matrix.mul_one]
  exact ⟨e, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, X.gb.2, ← this, Matrix.mul_assoc, e], by
    rw [Matrix.mul_assoc, X.gb.2, Matrix.mul_assoc, this, ← Matrix.mul_assoc, ← X.gb.2, ← Matrix.mul_assoc, X.gb.1, Matrix.one_mul]⟩
theorem w213904.v489123 {n : ℂ} (he : e' = n • e ^ k) (f : Fin (c.N + 1) → w902096 D) (w : w902096 D) (h : w.1 = w234091.v778588 c fun i => (f i).1) :
    (R.w874362 fun i => e' * τ (f i)).det = (n ^ (c.N + 1) * ν) • (e ^ ((c.N + 1) * k + 1) * τ w) := by
  simp only [he, smul_mul_assoc]
  rw [w820187, det_smul_of_tower, ← X.wr k f w h, Fintype.card_fin, mul_smul]

variable (a2 : w810138.F.w410957) (hc : Lie.w725101) (ce : Lie.w264051) (cn : w731612) (lv : w581521.F.w249175) (w924829 : w581521.F.w311857) (w059456 : w581521.F.w406020) (w858088 : w581521.F.w600746)
  (wo : v783488.w580855) (wz : w023450) (w732350 : w563233) (sl : SL) (pc : w234091.w516496) (hk : w234091.w678707) (w : v568754.w654877 D 3 (C.θ 3) k) (g : w486039 C c k ζ z) (h : D.w296332 y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : w456816 C i₀ y ≠ 0) (hI : v778588 c (v401834 C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * w456816 C i₀ y)⁻¹ • e ^ k)
include a2 hc ce cn lv w924829 w059456 w858088 wo wz w732350 sl pc hk w g h h0 hI he
theorem w381093 (a : D.v463352 D α) : ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u : Fin (C.r 3) ⊕ Fin (C.r 3) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (∀ ν, w123946 (P.coeff ν) ∧ ∀ t r, w123946 ((Q t r).coeff ν)) ∧ (∀ t, w123946 (R.ev (Γ t))) ∧
    R.ev (aeval Γ P) = 1 ∧ (∀ j (f : w902096 D), f.1 = v674267 C k α j → Γ (u j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (u (.inl (I r))) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (.inl (I r)))) := by
  haveI := X.dom
  obtain ⟨M, p, d, f₁, -⟩ := w476118 c lv wo sl w a
  have w277002 := (C.base M p d).1
  obtain ⟨k', w'⟩ : ∃ k', v568754.w654877 D M (C.θ M) k' := w277002.full
  obtain ⟨t₀, n0⟩ : ∃ t, v401834 C M t y ≠ 0 := Function.ne_iff.1 (w277002.model.ne y h.1)
  have w941228 : ∀ j, D.w387038 M k (v674267 C k α j) := Sum.rec (fun i => w995273 lv d (w854350 w i)) f₁
  have w665339 := fun J => w165817 c wo (F := w353116 C k M α ∘ J) fun _ => w186267 (w854350 w' _) (w941228 _)
  have w492572 := (w657737 c (α := α) hc ce cn w w' t₀ I h.1).trans_ne (mul_ne_zero (pow_ne_zero _ n0) hI)
  have al := fun x m => w877683 c (x := x) a2 hc ce cn lv w059456 w858088 wo wz w732350 sl pc hk w p d w' g m a t₀ I
  have ar := fun x m => w224887 (C := C) (x := x) a2 w059456 w858088 pc hk p d m a t₀
  let m : _ → w902096 D := fun t => ⟨v401834 C M t, w277002.w499379 t⟩
  let η : _ → w902096 D := fun j => ⟨v674267 C k α j, (w941228 j).1⟩
  let H : _ × _ → A := fun q => e ^ (k' + k) * τ (m q.1 * η q.2)
  have hD : ∀ J, (R.w874362 (H ∘ J)).det = ν • (e ^ ((c.N + 1) * (k' + k) + 1) * τ ⟨_, (w665339 J).1⟩) := fun J =>
    (X.wr (k' + k) (fun i => m (J i).1 * η (J i).2) _ rfl).symm
  generalize hb : (fun r => (t₀, Sum.inl (I r))) = b at w492572 al
  generalize (c.N + 1) * (k' + k) + 1 = j at w665339 hD
  choose Q w087246 w105579 using fun J => (w'.2 j fun x => v778588 c (w353116 C k M α ∘ J) x * v778588 c (w353116 C k M α ∘ b) x ^ (k' - 1)).1
    (by rw [w766485 w'.1]; exact w186267 (w665339 J) (w233756 (w665339 b) _))
  have hs : ∀ x, v401834 C M t₀ x ≠ 0 → ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous j →
      eval (C.θ M x) Q = v401834 C M t₀ x ^ j * eval (v343061 (C.θ M) t₀ x) Q := fun x n Q q =>
    (congrArg (eval · Q) (funext fun j => (mul_div_cancel₀ _ n).symm)).trans (w406886.w145791 q _ _)
  obtain ⟨l, Λ, l1, w079641, w166225⟩ := proj (Fin (C.r M)) (right_ne_zero_of_mul ((hs y n0 _ (w087246 b)).symm.trans_ne
    ((w105579 b y h.1).symm.trans_ne (mul_ne_zero w492572 (pow_ne_zero _ w492572)))))
  have w358612 := fun J => (w166225 _).1 _ (w087246 J)
  have w951490 : ∀ Q x, (aeval m Q).1 x = eval (C.θ M x) Q := fun Q x => w191094 ((Pi.evalAlgHom ℂ _ x).comp (w902096 D).val) m Q
  have rel : ∀ J, τ (aeval m (map w340002.subtype (Λ (Q b))) * ⟨_, (w665339 J).1⟩ - aeval m (map w340002.subtype (Λ (Q J))) * ⟨_, (w665339 b).1⟩) = 0 :=
    fun J => (X.ev _).2.2 (den c w924829 w059456 (Subtype.prop _) (mul_mem (m t₀).2 (w665339 b).1) h.1 (mul_ne_zero n0 w492572) fun x o n => by
      obtain ⟨n1, w570428⟩ : v401834 C M t₀ x ≠ 0 ∧ v778588 c (w353116 C k M α ∘ b) x ≠ 0 := mul_ne_zero_iff.1 n
      have e : eval (v343061 (C.θ M) t₀ x) (Q J) = eval (v343061 (C.θ M) t₀ x) (Q b) *
          (v778588 c (w353116 C k M α ∘ J) x / v778588 c (w353116 C k M α ∘ b) x) := mul_left_cancel₀ (pow_ne_zero j n1) (by
        rw [← mul_assoc, ← hs x n1 _ (w087246 J), ← hs x n1 _ (w087246 b), ← w105579 J x o.1, ← w105579 b x o.1]
        field_simp)
      change (aeval m _).1 x * v778588 c (w353116 C k M α ∘ J) x - (aeval m _).1 x * v778588 c (w353116 C k M α ∘ b) x = 0
      rw [w951490, w951490, hs x n1 _ (w358612 b), hs x n1 _ (w358612 J), (w166225 _).2 _ (ar x o), (w166225 _).2 _ (ar x o), e, w079641 _ _ (al x o J)]
      field_simp
      ring)
  have e0 := X.ne.1
  obtain ⟨w644953, hω⟩ := (X.loc (e ^ k' * τ (m t₀)) (by
    rw [map_mul, map_pow, (X.ev _).1]; exact mul_ne_zero (pow_ne_zero _ e0) n0)).exists_left_inv
  obtain ⟨ω, w399353⟩ : ∃ ω, ω = (R.ev e ^ k * w456816 C i₀ y)⁻¹ • w644953 := ⟨_, rfl⟩
  have w618849 : ∀ q, R.ev (ω * H q) = v343061 (C.θ M) t₀ y q.1 * (v674267 C k α q.2 y / w456816 C i₀ y) := fun q => by
    have := congrArg R.ev hω
    rw [map_mul, map_one] at this
    simp only [w399353, H, map_mul, map_pow, map_smul, eq_inv_of_mul_eq_one_left this, (X.ev _).1, smul_eq_mul]
    change _ * (_ * v401834 C M t₀ y)⁻¹ * (_ * (v401834 C M q.1 y * v674267 C k α q.2 y)) = v401834 C M q.1 y / v401834 C M t₀ y * _
    field_simp
    ring
  let Q' := fun J => rename (fun t => (t, Sum.inl (β := Fin (C.r 3)) i₀)) (map w340002.subtype (Λ (Q J)))
  have w691979 : ∀ J, aeval (fun q => ω * H q) (Q' J) =
      τ (aeval m (map w340002.subtype (Λ (Q J)))) * (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j := fun J => by
    rw [aeval_rename, w191094, ← w964983.v715206.v526583 _ _ (w358612 J)]
    exact congrArg (aeval · _) (funext fun t => by simp only [Function.comp, H, map_mul]; ring)
  have w109557 : (R.w874362 (H ∘ b)).det ≠ 0 := fun q => by
    have := congrArg R.ev q
    rw [hD, map_smul, map_mul, map_pow, (X.ev _).1, map_zero] at this
    exact mul_ne_zero X.ne.2 (mul_ne_zero (pow_ne_zero _ e0) w492572) this
  have key : ∀ t (x : A) (y : _ → A), (R.w874362 (H ∘ b)).det * x = ∑ r, (R.w874362 (Function.update (H ∘ b) r (H t))).det * y r →
      aeval (fun q => ω * H q) (Q' b) * x = ∑ r, aeval (fun q => ω * H q) (Q' (Function.update b r t)) * y r :=
    fun t x y q => mul_left_cancel₀ w109557 (by
      rw [mul_left_comm, q, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have := rel (Function.update b r t)
      rw [map_sub, map_mul, map_mul] at this
      rw [← Function.comp_update, hD, hD, w691979, w691979, Algebra.smul_def, Algebra.smul_def]
      linear_combination (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j * algebraMap ℂ A ν * e ^ j * y r * this)
  have ac : ∀ J ν, w123946 ((Q' J).coeff ν) := fun J ν => by
    simp only [Q', ← map_rename, coeff_map]; exact w556295.1 (Subtype.prop _)
  refine ⟨_, inferInstance, fun q => ω * H q, fun j => (t₀, j), Q' b, fun t r => Q' (Function.update b r t),
    fun ν => ⟨ac _ _, fun _ _ => ac _ _⟩, fun q => ?_, ?_, fun j f q => ?_, fun t => ?_⟩
  · exact (w618849 q).symm ▸ (ar y h _).mul ((w695207 c a2 w059456 w858088 pc hk g h a i₀).1 _)
  · rw [w191094, aeval_rename, ← l1, ← (w166225 _).2 _ (ar y h)]
    exact congrArg (eval · _) (funext fun t => (w618849 _).trans ((congrArg _ (div_self h0)).trans (mul_one _)))
  · obtain rfl : f = η j := Subtype.ext q
    simp only [H, he, w399353, map_mul, smul_mul_assoc]
    exact congrArg _ (by linear_combination e ^ k * τ (η j) * hω)
  obtain ⟨c1, c2⟩ := w627130 R (H ∘ b) (H t)
  subst hb
  refine ⟨key t _ _ ?_, fun a => key t _ _ ?_⟩
  · rw [mul_left_comm, c1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _
  · simp only [Derivation.leibniz, smul_eq_mul]
    rw [mul_add, mul_left_comm, ← mul_assoc _ (H t), c1, c2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [Function.comp]; ring

variable {t : Fin (C.r 3) → w902096 D} (ht : ∀ i, (t i).1 = w456816 C i) (a : D.v463352 D α) (b : v481252 D α y = y)
include ht
omit a2 hc ce cn lv w924829 w059456 w858088 wz w732350 sl pc hk g h hI h0 in
theorem w371869 : (e721402 R ((fun i => e' * τ (t i)) ∘ I)).det = (R.ev e ^ k * w456816 C i₀ y)⁻¹ ^ (c.N + 1) * ν *
    (R.ev e ^ ((c.N + 1) * k + 1) * v778588 c (v401834 C 3 ∘ I) y) := by
  rw [← w903784, show (R.w874362 ((fun i => e' * τ (t i)) ∘ I)).det = _ from X.v489123 he (t ∘ I) ⟨_, (w165817 c wo (F := v401834 C 3 ∘ I)
    fun _ => w854350 w _).1⟩ (congrArg (v778588 c) (funext fun i => (ht (I i)).symm)), map_smul, map_mul, map_pow, (X.ev _).1]
  rfl
omit a2 hc ce cn lv w924829 w059456 w858088 wz w732350 sl pc hk g h in
theorem w797509 : (e721402 R ((fun i => e' * τ (t i)) ∘ I)).det ≠ 0 := (w371869 X wo w he ht).trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _
  (inv_ne_zero (mul_ne_zero (pow_ne_zero _ X.ne.1) h0))) X.ne.2) (mul_ne_zero (pow_ne_zero _ X.ne.1) hI))
include a b
theorem w516934 : ∃ ψ, R.Sub ψ (G * v083616 α * B) ∧ ∃ l, l = (G * v083616 α * B).det ^ k ∧ (∀ i (f : w902096 D), f.1 = v728589 α k (w456816 C i) →
    e' * τ f = l • ψ (e' * τ (t i))) ∧ w123946 l ∧ l ≠ 0 ∧ ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u u' : Fin (C.r 3) → ι)
    (P : MvPolynomial ι ℂ) (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (∀ ν, w123946 (P.coeff ν) ∧ ∀ t r, w123946 ((Q t r).coeff ν)) ∧
    (∀ t, w123946 (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ i, Γ (u i) = e' * τ (t i) ∧ Γ (u' i) = l • ψ (e' * τ (t i))) ∧
    (∀ a t, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (I r)))) ∧
    ∃ J, (∀ r s, w123946 (J r s)) ∧ (of fun r s => R.ev (aeval Γ (Q (u' (I r)) s))) = l • J ∧
      J * e721402 R ((fun i => e' * τ (t i)) ∘ I) = e721402 R ((fun i => e' * τ (t i)) ∘ I) * w683382 1 0 (G * v083616 α * B) := by
  obtain ⟨ψ, s1, s2⟩ := X.sub α a b
  obtain ⟨M, -, -, f₁, -⟩ := w476118 c lv wo sl w a
  obtain ⟨ι, _, Γ, u, P, Q, p1, p2, w042049, w182631, w682313⟩ := w381093 X a2 hc ce cn lv w924829 w059456 w858088 wo wz w732350 sl pc hk w g h h0 hI he a
  generalize G * v083616 α * B = T at s1 s2 ⊢
  have e1 : ∀ i (f : w902096 D), f.1 = v728589 α k (w456816 C i) → e' * τ f = T.det ^ k • ψ (e' * τ (t i)) := fun i f q => by
    rw [he, smul_mul_assoc, smul_mul_assoc, s2 k (t i) f (by rw [q, ht]), map_smul, smul_comm]
  have e2 := fun i => w182631 (.inl i) _ (ht i)
  have w694113 := fun i => w182631 (.inr i) ⟨_, (f₁ i).1⟩ rfl
  have w033666 := fun i => (w694113 i).trans (e1 i _ rfl)
  have w574061 : R.ev e' * w456816 C i₀ y = 1 := by
    rw [he, map_smul, map_pow, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ X.ne.1) h0)]
  have w727708 : R.ev (Γ (u (.inr i₀))) = T.det ^ k := by rw [w033666, map_smul, (s1 _).1, map_mul, (X.ev _).1, ht, w574061, smul_eq_mul, mul_one]
  have w702372 : T.det ^ k ≠ 0 := by
    rw [← w727708, w694113, map_mul, (X.ev _).1]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one w574061) (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (w542547 cn a h.1)))
  refine ⟨ψ, s1, _, rfl, e1, w727708 ▸ p2 _, w702372, ι, inferInstance, Γ, u ∘ .inl, u ∘ .inr, P, Q, p1, p2, w042049, fun i => ⟨e2 i, w033666 i⟩,
    fun a t => (w682313 t).2 a, _, fun r s => ?_, (smul_inv_smul₀ w702372 _).symm, ?_⟩
  · exact (w727708 ▸ p2 _ : w123946 _).inv.mul (by rw [of_apply, w191094]; exact w770556 (fun ν => (p1 ν).2 _ _) p2)
  rw [smul_mul_assoc, inv_smul_eq_iff₀ w702372, ← w291233 s1]
  ext r j
  refine Fin.cases ?_ (fun j => ?_) j
  · have := congrArg R.ev (w682313 (u (.inr (I r)))).1
    simp only [map_mul R.ev (aeval _ _), w042049, one_mul, map_sum, e2, w033666, map_smul] at this
    exact this.symm
  · have := congrArg R.ev ((w682313 (u (.inr (I r)))).2 j)
    simp only [map_mul R.ev (aeval _ _), w042049, one_mul, map_sum, e2, w033666, Derivation.map_smul, map_smul] at this
    exact this.symm

variable {O : ValuationSubring ℂ} {γ : O.ValueGroup} (w674276 : 1 < γ)
  (hγ : ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → v083616 α *ᵥ v = μ • v → O.valuation μ = γ)
include hγ
omit a2 hc ce cn lv w924829 w059456 w858088 wo wz w732350 sl pc hk w g h h0 hI he ht in
theorem w944868 {ξ : Fin c.N → ℂ} {μ : ℂ} (n : ξ ≠ 0) (q : (G * v083616 α * B) *ᵥ ξ = μ • ξ) : O.valuation μ = γ :=
  hγ (B *ᵥ ξ) μ (fun z => n (by rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec, z, mulVec_zero]))
    (by rw [mulVec_mulVec, (X.w731930 a b).1]) (by rw [mulVec_mulVec, (X.w731930 a b).2.1, ← mulVec_mulVec, q, mulVec_smul])
include w674276
theorem w902666 (w070244 : w878822) (sp : ⨆ μ, Module.End.eigenspace (v083616 α).mulVecLin μ = ⊤) : ∃ (P : w427199 c.N ℂ) (Λ : Fin c.N → ℂ), P.det ≠ 0 ∧
    P⁻¹ * G * v083616 α * (B * P) = diagonal Λ ∧ (∀ a, w123946 (Λ a)) ∧ ∀ i j, w123946 (e721402 (w910061 R P) ((fun i => e' * τ (t i)) ∘ I) i j) := by
  obtain ⟨ψ, -, l, -, -, -, -, ι, _, Γ, u, u', P, Q, -, p2, -, w182631, -, J, w630743, -, w367541⟩ :=
    w516934 X a2 hc ce cn lv w924829 w059456 w858088 wo wz w732350 sl pc hk w g h h0 hI he ht a b
  obtain ⟨P, Λ, p, w087246, w105579, w358612⟩ := w070244 _ J _ _ w630743 (fun i => by have := p2 (u (I i)); rwa [(w182631 _).1] at this) (w797509 X wo w h0 hI he ht) w367541
    (eq_top_iff.2 fun ξ _ => by
      rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec]
      refine (sp.ge.trans (iSup_le fun μ v q => ?_ : _ ≤ Submodule.comap G.mulVecLin
        (⨆ μ, Module.End.eigenspace (G * v083616 α * B).mulVecLin μ))) (Submodule.mem_top (x := B *ᵥ ξ))
      refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.2 ?_)
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (X.w731930 a b).2.2, ← mulVec_mulVec,
        show v083616 α *ᵥ v = μ • v from Module.End.mem_eigenspace_iff.1 q, mulVec_smul]) fun q => by
      obtain ⟨ξ, n, q⟩ := exists_mulVec_eq_zero_iff.2 q
      rw [sub_mulVec, sub_eq_zero, one_mulVec] at q
      exact w674276.ne ((map_one _).symm.trans (w944868 X a b hγ n (q.trans (one_smul _ _).symm)))
  exact ⟨P, Λ, p, by rw [← nonsing_inv_mul_cancel_left _ (diagonal Λ) p.isUnit, ← w087246]; simp only [Matrix.mul_assoc], w105579,
    (w914547 R P _).symm ▸ w358612⟩
theorem w927250 (li : w895011) {Λ : Fin c.N → ℂ} (d : G * v083616 α * B = diagonal Λ) (w105579 : ∀ a, w123946 (Λ a))
    (w358612 : ∀ i j, w123946 (e721402 R ((fun i => e' * τ (t i)) ∘ I) i j)) :
    ∃ (K : w870640) (c : ℕ), FiniteDimensional ℚ K ∧ ∀ M, N.w117227 K (R.w515110 (fun i => e' * τ (t i)) M) (2 ^ (M + 2) ^ c) := by
  obtain ⟨ψ, s, l, -, -, l1, w702372, ι, _, Γ, u, u', P, Q, p1, p2, w042049, w182631, w682313, J, -, w630743, w367541⟩ :=
    w516934 X a2 hc ce cn lv w924829 w059456 w858088 wo wz w732350 sl pc hk w g h h0 hI he ht a b
  have v : ∀ i, O.valuation (Λ i) = γ := fun i => w944868 X a b hγ (ξ := Pi.single i 1) (by simp) (by
    rw [d, diagonal_mulVec_single, ← Pi.single_smul]; rfl)
  rw [d] at s w367541
  obtain ⟨K, m, f, H⟩ := li A _ R ι _ Γ (u ∘ I) (u' ∘ I) P Q l Λ p1 l1 (fun i => ⟨w105579 i, fun r => by
    rw [Function.comp_apply, (w182631 _).1]; exact w358612 r i.succ⟩) p2 w042049 w682313 (fun w r => by
      rw [Function.comp_apply, Function.comp_apply, (w182631 _).1, (w182631 _).2, w496401, w872238 s, mul_assoc]) fun w' n => by
    have w285451 : O.valuation (w'.map Λ).prod = γ ^ w'.length := by
      clear n
      induction w' with
      | nil => simp
      | cons i w ih => rw [List.map_cons, List.prod_cons, map_mul, ih, v, List.length_cons, pow_succ']
    refine left_ne_zero_of_mul (b := (e721402 R ((fun i => e' * τ (t i)) ∘ I)).det) ?_
    rw [← det_mul, show (of fun r s => R.ev (aeval Γ (Q ((u' ∘ I) r) s))) = l • J from w630743, mul_smul, ← smul_sub, smul_mul_assoc,
      sub_mul, w367541, smul_mul_assoc, one_mul, ← mul_one (_ • e721402 R _), smul_mul_assoc, ← mul_smul_comm, ← mul_sub, w399383,
      smul_one_eq_diagonal, diagonal_sub, det_smul, det_mul, det_diagonal]
    refine mul_ne_zero (pow_ne_zero _ w702372) (mul_ne_zero (w797509 X wo w h0 hI he ht) (Finset.prod_ne_zero_iff.2 fun i _ q => ?_))
    have q := w285451.symm.trans (congrArg O.valuation (sub_eq_zero.1 q))
    have := pow_lt_pow_right₀ w674276 (show 1 < w'.length from n)
    rw [pow_one, q] at this
    revert this
    exact Fin.cases (fun q => w674276.not_gt (q.trans_eq (map_one _))) (fun i q => q.ne (v i).symm) i
  exact ⟨K, m, f, fun M => (H M).imp fun _ q => ⟨q.1, q.2.1, fun x ⟨i, w, n, e⟩ => q.2.2 x ⟨u i, w, n, (w182631 i).1.symm ▸ e⟩⟩⟩

omit X w g h h0 hI he ht a b w674276 hγ in
theorem w399938 (ex : w051868) (w962180 : w192675) (w070244 : w878822) (li : w895011) (sz : w159975) : w332746 := fun D C c k w ζ z y g h => by
  classical
  obtain ⟨A, _, _, R₀, τ, e, B₀, G₀, x1, w838305, w862646, w023185, w330657, w291764, w252284, w736149⟩ := ex D c y h.1
  have X₀ : w213904 c y R₀ τ e B₀ G₀ 1 :=
    ⟨x1, w838305, ⟨w862646, w023185⟩, ⟨w330657, one_ne_zero⟩, w291764, fun k f w q => (one_smul _ _).trans (w252284 k f w q), w736149⟩
  have w277002 := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₀, h0⟩ : ∃ i, w456816 C i y ≠ 0 := Function.ne_iff.1 (w277002.model.ne y h.1)
  obtain ⟨I, hI⟩ : ∃ I, v778588 c (v401834 C 3 ∘ I) y ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl w277002 c y h.1).2
  obtain ⟨t, ht⟩ : ∃ t : _ → w902096 D, ∀ i, (t i).1 = w456816 C i := ⟨fun i => ⟨w456816 C i, w277002.w499379 i⟩, fun _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e', e' = (R₀.ev e ^ k * w456816 C i₀ y)⁻¹ • e ^ k := ⟨_, rfl⟩
  obtain ⟨g₀, a₀, b₀, sp, O, γ, w674276, hγ⟩ := w962180 D y h
  obtain ⟨P, Λ, p, w087246, w105579, w358612⟩ := w902666 X₀ a2 hc ce cn lv w924829 w059456 w858088 wo wz w732350 sl pc hk w g h h0 hI he ht a₀ b₀ w674276 hγ w070244 sp
  have X := X₀.w910061 p
  replace he : e' = ((w910061 R₀ P).ev e ^ k * w456816 C i₀ y)⁻¹ • e ^ k := he
  generalize w910061 R₀ P = R, B₀ * P = B, P⁻¹ * G₀ = G, P.det * 1 = ν at X he w087246 w358612
  obtain ⟨K₁, c₁, f₁, H₁⟩ := w927250 X a2 hc ce cn lv w924829 w059456 w858088 wo wz w732350 sl pc hk w g h h0 hI he ht a₀ b₀ w674276 hγ li w087246 w105579 w358612
  have w492572 := w797509 X wo w h0 hI he ht
  have e0 := X.ne.1
  have w095620 := X.ne.2
  have PD : ∀ α, D.v463352 D α → v481252 D α y = y → ∃ ψ, R.Sub ψ (G * v083616 α * B) ∧ (∀ i (f : w902096 D), f.1 = v728589 α k (w456816 C i) →
      e' * τ f = (G * v083616 α * B).det ^ k • ψ (e' * τ (t i))) ∧ ∀ r s, w123946 ((G * v083616 α * B) r s) := fun α a b => by
    obtain ⟨ψ, s, l, rfl, q, -, -, ι, _, Γ, u, u', P, Q, -, -, -, -, -, J, w630743, -, w367541⟩ :=
      w516934 X a2 hc ce cn lv w924829 w059456 w858088 wo wz w732350 sl pc hk w g h h0 hI he ht a b
    exact ⟨ψ, s, q, fun r s => (w442056 w630743 w358612 w492572 w367541).2 r.succ s.succ⟩
  choose ψ s1 s2 w624511 using PD
  obtain ⟨n, hn⟩ : ∃ n, n = (R.ev e ^ k * w456816 C i₀ y)⁻¹ := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ inv_ne_zero (mul_ne_zero (pow_ne_zero _ e0) h0)
  obtain ⟨z', hz⟩ : ∃ z', z' = z * n ^ ((c.N + 1) * k + 1) / (n ^ (c.N + 1) * ν) ^ k := ⟨_, rfl⟩
  have az : w123946 z' := by
    have o := (D.w499190 3).one_mem
    have := ((w695207 c a2 w059456 w858088 pc hk g h ((lv D 3).2 1 (v783488.w851393.w206181 o)) i₀).2 (I, 0, I 0)).mul
      ((w442056 w358612 w358612 w492572 rfl).1.pow k).inv
    rw [w128421, w072504 c (F' := w456816 C ∘ I) (fun j x m => by
      rcases eq_or_ne j 0 with rfl | n
      · rw [Function.update_self, w028910]; exact w666471 cn (w854350 w _) o m
      · rw [Function.update_of_ne n]) h.1, ← pow_succ', Nat.sub_add_cancel w.1, w371869 X wo w he ht, ← hn] at this
    convert this using 1
    replace hI : v778588 c (w456816 C ∘ I) y ≠ 0 := hI
    change _ = _ * ((_ * (_ * v778588 c (w456816 C ∘ I) y)) ^ k)⁻¹
    have w310890 := mul_ne_zero (pow_ne_zero (c.N + 1) n0) w095620
    generalize n ^ (c.N + 1) * ν = μ, (c.N + 1) * k + 1 = j at hz w310890 ⊢
    rw [hz, hn, inv_pow]
    simp only [mul_pow, ← pow_mul, mul_comm j k]
    field_simp
  rw [← hn] at he
  obtain ⟨l, l1, w079641⟩ := w146188
  let E : Option (Fin c.N × Fin c.N × Fin D.n × Fin D.n) → ℂ := fun o => o.elim z' fun q => l (G q.1 q.2.2.1 * B q.2.2.2 q.2.1)
  haveI := IntermediateField.finiteDimensional_adjoin (S := Set.range E) (K := ℚ) (Set.forall_mem_range.2 fun o =>
    IsAlgebraic.isIntegral (Option.rec az (fun _ => (w079641 _).1) o))
  let K := K₁ ⊔ IntermediateField.adjoin ℚ (Set.range E)
  obtain ⟨d₀, d1, d2⟩ := w115031 (k := K) (Finset.univ.image E) fun a m => (le_sup_right : _ ≤ K)
    (IntermediateField.subset_adjoin _ _ (by simpa using m))
  replace d2 := fun o => d2 _ (Finset.mem_image_of_mem E (Finset.mem_univ o))
  obtain ⟨m, m0, hm⟩ := w006465 h.1
  obtain ⟨c₂, H₂⟩ := sz K c.N k
  obtain ⟨c₀, H₀⟩ : w497977 fun W => (W + (2 * W ^ c₁ + m * d₀ * (D.n * D.n + 1))) ^ c₂ := by pb
  refine ⟨A, inferInstance, inferInstance, R, τ, e', K, c₀, t, X.dom, X.loc, fun q => ?_, inferInstance, fun f => (X.ev f).2, ht,
    ⟨I, (w903784 R _).trans_ne w492572⟩, fun q M p => ?_⟩
  · have := congrArg R.ev (he.symm.trans q)
    rw [map_smul, map_pow, map_zero] at this
    exact mul_ne_zero n0 (pow_ne_zero _ e0) this
  obtain ⟨d₁, p₁, b₁, j₁⟩ := w689697 (H₁ (M + 1))
  have pp : 0 < d₁ * (q * (m * d₀ * (D.n * D.n + 1))) := by positivity
  obtain ⟨d, u1, w780697, w991243⟩ := H₂ A R _ {α // w802580 D q α ∧ v481252 D α y = y} (fun i => e' * τ (t i)) (fun α => ψ α α.2.1.1 α.2.2)
    (fun α => G * v083616 α.1 * B) z' M (2 * (M + q + 2) ^ c₁ + (q + m * d₀ * (D.n * D.n + 1))) (fun α => s1 _ _ _) (w519644 pp (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (b₁.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
        (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)) (by
      rintro x (o | rfl | ⟨α, r, s, rfl⟩)
      · exact w224615.up ⟨(le_sup_left : _ ≤ K) (j₁ x o).1, (j₁ x o).2⟩ (dvd_mul_right _ _) pp
      · exact (d2 none).up ⟨d₁ * q * m * (D.n * D.n + 1), by ring⟩ pp
      have := (w079641 1).2 _ (w624511 _ α.2.1.1 α.2.2 r s)
      rw [l1, mul_one] at this
      rw [← this, show (G * v083616 α.1 * B) r s = ∑ o : Fin D.n × Fin D.n, α.1 o.2 o.1 * (G r o.2 * B o.1 s) by
        simp only [mul_apply, Fintype.sum_prod_type, Finset.sum_mul, map_apply, mul_comm (G _ _), mul_assoc], map_sum]
      refine (w769672 (D := q * m * d₀) (m := D.n * D.n + 1) (fun o _ => ?_) (by simp)).up ⟨d₁, by ring⟩ pp
      rw [(w079641 _).2 _ (isAlgebraic_rat ℚ _)]
      exact (hm K q _ p α.2.1 α.2.2 _ _).mul (d2 (some (r, s, o.2, o.1)))))
  have le : (2 : ℝ) ^ (M + (2 * (M + q + 2) ^ c₁ + (q + m * d₀ * (D.n * D.n + 1))) + 2) ^ c₂ ≤ 2 ^ (M + q + 2) ^ c₀ :=
    pow_le_pow_right₀ one_le_two (le_of_eq_of_le (congrArg (· ^ c₂) (by ring)) (H₀ _ (by omega)))
  refine ⟨d, u1, w780697.trans le, fun x o => (w991243 x (o.imp_right ?_)).imp_right (And.imp_right fun q τ => (q τ).trans le)⟩
  rintro ⟨⟨f, α, a, w802905, w538570, w179563⟩, w', n', rfl⟩
  refine ⟨(⟨α, w802905, w538570⟩, a), w', n', congrArg _ ?_⟩
  obtain ⟨M', -, d', f₂, -⟩ := w476118 c lv wo sl w w802905.1
  have f₀ : ∀ i, D.w387038 M' k ((w456816 C ∘ a.1) i) := fun i => w995273 lv d' (w854350 w (a.1 i))
  have tt : Subtype.val ∘ t = w456816 C := funext ht
  let w₁ : w902096 D := ⟨_, (w165817 c wo (w215508 _ f₀ (f₂ a.2.2) a.2.1)).1⟩
  let w₂ : w902096 D := ⟨_, (w165817 c wo f₀).1⟩
  have e1 := X.v489123 he (Function.update (t ∘ a.1) a.2.1 ⟨_, (f₂ a.2.2).1⟩) w₁ (congrArg (v778588 c)
    ((Function.comp_update Subtype.val _ _ _).trans (by rw [← Function.comp_assoc, tt])).symm)
  have e2 := X.v489123 he (t ∘ a.1) w₂ (congrArg (v778588 c) (congrArg (· ∘ a.1) tt).symm)
  obtain rfl : f = z • (w₁ * w₂ ^ (k - 1)) := Subtype.ext w179563
  refine Eq.trans ?_ (congrArg₂ (fun u v => z' • (u * v ^ (k - 1))) ((congrArg (fun F => (R.w874362 F).det)
    ((congrArg (Function.update _ _) (s2 α w802905.1 w538570 a.2.2 ⟨_, (f₂ a.2.2).1⟩ rfl).symm).trans
      (Function.comp_update (fun f => e' * τ f) (t ∘ a.1) _ _).symm)).trans e1) e2).symm
  change e' ^ ((c.N + 1) * k + 1) * τ (z • (w₁ * w₂ ^ (k - 1))) = _
  generalize (c.N + 1) * k + 1 = j at hz ⊢
  rw [he, smul_pow, ← pow_mul, w766485 w.1, smul_pow, smul_mul_smul_comm, ← pow_succ', Nat.sub_add_cancel w.1, smul_smul, hz,
    div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) w095620)), map_smul, smul_mul_smul_comm, mul_comm z, map_mul, map_pow]
  exact congrArg _ (by ring)

end w581521.w624951.P
