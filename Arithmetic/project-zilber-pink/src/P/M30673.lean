import P.M82696
import P.M18778
import P.M36426

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w624951.P
open Matrix Complex MvPolynomial w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.H w581521.N.w334136 w810138.w250134
open w581521.w234091 (v778588 SL w563233 w023450)
open w581521.w234091.w801962 (w047497)
open w581521.v783488 (w122178)
open w581521.v783488.w505966 (w683382 w686464)
open w810138.F (w340002 v343061)
open w399838.w693945 (v381367 up w641148 w220534 w400815 w743159 w658188)
open w399838.w624951 (v604374 w109143 v504839 v104270 w653472 v644959 v754230 v751435 w156992 w094256 w871030 w261621 w086616)
variable {D : w063846} {C : D.v410370} {c : w122178 D} {k : ℕ} {α : w427199 D.n ℚ} {y : w295602 D.n ℝ} {ζ z : ℂ} {A : Type} [CommRing A] [Algebra ℂ A]
  {R : w580425 A c.N} {τ : w902096 D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : w213904 c y R τ e B G ν)
  (a2 : w810138.F.w410957) (hc : Lie.w725101) (ce : Lie.w264051) (cn : w731612) (lv : w581521.F.w249175) (w924829 : w581521.F.w311857) (w059456 : w581521.F.w406020) (w858088 : w581521.F.w600746)
  (wo : v783488.w580855) (wz : w023450) (w732350 : w563233) (sl : SL) (pc : w234091.w516496) (hk : w234091.w678707) (w : v568754.w654877 D 3 (C.θ 3) k) (g : w486039 C c k ζ z) (h : D.w296332 y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : w456816 C i₀ y ≠ 0) (hI : v778588 c (v401834 C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * w456816 C i₀ y)⁻¹ • e ^ k)
include X a2 hc ce cn lv w924829 w059456 w858088 wo wz w732350 sl pc hk w g h h0 hI he
theorem w251777 (a : D.v463352 D α) {M k' : ℕ} (p : 0 < M) (d : 3 ∣ M) (f₁ : ∀ i, D.w387038 M k (v728589 α k (w456816 C i))) (w' : v568754.w654877 D M (C.θ M) k')
    {t₀ : Fin (C.r M)} (n0 : v401834 C M t₀ y ≠ 0) : ∃ (Γ : Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3)) → A) (P : MvPolynomial _ ℂ)
    (Q : _ → Fin (c.N + 1) → MvPolynomial _ ℂ), (P.IsHomogeneous ((c.N + 1) * (k' + k) + 1) ∧
      ∀ t r, (Q t r).IsHomogeneous ((c.N + 1) * (k' + k) + 1)) ∧
    (∀ q, R.ev (Γ q) = v343061 (C.θ M) t₀ y q.1 * (v674267 C k α q.2 y / w456816 C i₀ y)) ∧
    (∃ ω, ∀ q (f : w902096 D), f.1 = w353116 C k M α q → Γ q = τ f * ω) ∧ R.ev (aeval Γ P) = 1 ∧
    (∀ j (f : w902096 D), f.1 = v674267 C k α j → Γ (t₀, j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (t₀, .inl (I r)) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (t₀, .inl (I r))) := by
  haveI := X.dom
  have w277002 := (C.base M p d).1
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
  generalize (c.N + 1) * (k' + k) + 1 = j at w665339 hD ⊢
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
  refine ⟨fun q => ω * H q, Q' b, fun t r => Q' (Function.update b r t),
    ⟨(w358612 _).rename_isHomogeneous, fun _ _ => (w358612 _).rename_isHomogeneous⟩, w618849, ⟨ω * e ^ (k' + k), fun q f o => ?_⟩, ?_, fun j f q => ?_, fun t => ?_⟩
  · obtain rfl : f = m q.1 * η q.2 := Subtype.ext o
    exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)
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

variable {t : Fin (C.r 3) → w902096 D} (ht : ∀ i, (t i).1 = w456816 C i) (a : D.v463352 D α) (b : v481252 D α y = y) (ch : w581521.N.w722121) (w092225 : w964983.w388141)
  (w293545 : F.w982208) (pd : w399838.w624951.w978595) {w608293 : ℕ} (J₀ : w094256 C c k w608293 ζ z y α)
include ht a b ch w092225 w293545 pd J₀
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem w151674 : ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u : Fin (C.r 3) ⊕ Fin (C.r 3) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (Fintype.card ι ≤ w399838.A 2 w608293 ∧ w399838.v071449 (w399838.A 70 w608293) P ∧ ∀ t r, w399838.v071449 (w399838.A 70 w608293) (Q t r)) ∧
    (∀ t, w399838.w123946 (w399838.A 9 w608293) (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ j (f : w902096 D), f.1 = v674267 C k α j → Γ (u j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (u (.inl (I r))) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (.inl (I r)))) := by
  classical
  haveI := X.dom
  obtain ⟨M, k', p, d, w', sz, f₁, w685942, ⟨n0, s, s0, w743629⟩, w244168, w978985⟩ := J₀.w978985
  obtain ⟨sd, cm, sα, n1⟩ := J₀.sd
  have w774495 := sd.1
  obtain ⟨w617143, w020316, w209388, w574720, w251368⟩ : k ≤ w608293 ∧ k' ≤ w608293 ∧ C.r 3 ≤ w608293 ∧ C.r M ≤ w608293 ∧ c.N ≤ w608293 := by omega
  obtain ⟨t₀, n0⟩ : ∃ t, v401834 C M t y ≠ 0 := Function.ne_iff.1 n0
  obtain ⟨Γ, P, Q, p0, p1, ⟨ω, p2⟩, w042049, w182631, w682313⟩ := w251777 X a2 hc ce cn lv w924829 w059456 w858088 wo wz w732350 sl pc hk w g h h0 hI he a p d f₁ w' n0
  obtain ⟨l, l1, w079641⟩ : ∃ l, w399838.w123946 (w399838.A 4 w608293) l ∧ ∀ i, v728589 α k (w456816 C i) y = l * w456816 C i y := by
    obtain ⟨ψ, s1, s2⟩ := X.sub α a b
    refine ⟨(G * v083616 α * B).det ^ k, v644959 w774495 ?_ (v381367 w617143), fun i => mul_left_cancel₀ (pow_ne_zero k X.ne.1) ?_⟩
    · rw [show G * v083616 α * B = 1 + G * ((v083616 α - 1) * B) by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, X.gb.1, Matrix.mul_assoc, add_sub_cancel], det_one_add_mul_comm,
        Matrix.mul_assoc, X.gb.2]
      exact w399838.w624951.w816966 sd cm.2 sα
    have := congrArg R.ev (s2 k (t i) ⟨_, (f₁ i).1⟩ (by rw [ht]))
    rw [map_smul, (s1 _).1, map_mul, map_mul, map_pow, (X.ev _).1, (X.ev _).1, ht, smul_eq_mul] at this
    exact this.trans (mul_left_comm _ _ _)
  obtain ⟨t₁, P₀, t1, h1⟩ : ∃ (t₁ : ℂ) (P₀ : _ → MvPolynomial (Fin (C.r M)) ℂ), t₁ ≠ 0 ∧ ∀ j, (P₀ j).IsHomogeneous k ∧
      w399838.v071449 (w399838.A 9 w608293) (P₀ j) ∧ ∀ x ∈ D.X, w456816 C i₀ x ^ (k' - 1) * v674267 C k α j x = t₁ * eval (C.θ M x) (P₀ j) := by
    obtain ⟨⟨t₁, P₁, t1, h1⟩, t₂, P₂, t2, h2⟩ := w978985 i₀
    have w087246 : ∀ j, w399838.v071449 (w399838.A 0 w608293) (P₁ j) := fun j => ⟨(h1 j).1.totalDegree_le.trans w617143, (h1 j).2.1⟩
    have w105579 : ∀ j, w399838.v071449 (w399838.A 0 w608293) (P₂ j) := fun j => ⟨(h2 j).1.totalDegree_le.trans w617143, (h2 j).2.1⟩
    have w335936 : Fintype.card (Fin (C.r M)) ≤ w399838.A 0 w608293 := (Fintype.card_fin _).trans_le w574720
    have e1 := (h1 i₀).2.2 y h.1
    have e2 := (h2 i₀).2.2 y h.1
    have w694113 : eval (C.θ M y) (P₂ i₀) ≠ 0 := right_ne_zero_of_mul (e2.symm.trans_ne (mul_ne_zero (pow_ne_zero _ h0)
      (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (w542547 cn a h.1)))))
    have : w399838.w123946 (w399838.A 6 w608293) (t₂ / t₁) := by
      convert w653472 w774495 (v104270 w774495 l1 (w109143 (v751435 w774495 w335936 (v := s • C.θ M y) (w087246 i₀) w743629))) (w109143 (v751435 w774495 w335936 (v := s • C.θ M y) (w105579 i₀) w743629)) using 1
      simp only [w079641] at e1 e2
      rw [w406886.w145791 (h1 i₀).1, w406886.w145791 (h2 i₀).1, div_eq_div_iff t1 (mul_ne_zero (pow_ne_zero _ s0) w694113)]
      linear_combination s ^ k * l * e1 - s ^ k * e2
    refine ⟨t₁, Sum.elim P₁ fun j => MvPolynomial.C (t₂ / t₁) * P₂ j, t1, Sum.rec (fun j => ⟨(h1 j).1, v504839 (w087246 j), (h1 j).2.2⟩)
      fun j => ⟨(h2 j).1.C_mul _, v504839 (w399838.w624951.v958648 w774495 this (v504839 (w105579 j))), fun x m => ((h2 j).2.2 x m).trans ?_⟩⟩
    rw [Sum.elim_inr, map_mul, eval_C, ← mul_assoc, mul_div_cancel₀ _ t1]
  have v0 : ∀ q, w399838.w123946 (w399838.A 9 w608293) (R.ev (Γ q)) := fun q => by
    rw [p1]
    refine v104270 w774495 (w109143 (v754230 w774495 (x := C.θ M y) ⟨Function.ne_iff.2 ⟨t₀, n0⟩, s, s0, w743629⟩ q.1 t₀)) ?_
    obtain ⟨_, i | i⟩ := q
    · exact w109143 (v754230 w774495 w244168 i i₀)
    · change w399838.w123946 _ (v728589 α k (w456816 C i) y / _)
      rw [w079641, mul_div_assoc]
      exact w109143 (v104270 w774495 l1 (w109143 (v754230 w774495 w244168 i i₀)))
  have w941228 : ∀ q, D.w387038 M (k' + k) (w353116 C k M α q) := fun q => w186267 (w854350 w' _)
    (Sum.rec (motive := fun j => D.w387038 M k (v674267 C k α j)) (fun i => w995273 lv d (w854350 w i)) f₁ q.2)
  let φ : _ → w902096 D := fun q => ⟨_, (w941228 q).1⟩
  have w951490 : ∀ {κ : Type} (u : κ → _) (f : MvPolynomial κ ℂ) x, (aeval (fun o => φ (u o)) f).1 x = eval (fun o => w353116 C k M α (u o) x) f :=
    fun u f x => w191094 ((Pi.evalAlgHom ℂ _ x).comp (w902096 D).val) _ f
  have w322938 : ω ≠ 0 := fun o => by
    have := p1 (t₀, .inl i₀)
    rw [p2 _ (φ _) rfl, o, mul_zero, map_zero] at this
    exact mul_ne_zero (div_ne_zero n0 n0) (div_ne_zero h0 h0) this.symm
  have w476996 : ∀ {κ : Type} (u : κ → _) e (f : MvPolynomial κ ℂ), f.IsHomogeneous e →
      (aeval (fun o => Γ (u o)) f = 0 ↔ ∀ x ∈ D.X, eval (fun o => w353116 C k M α (u o) x) f = 0) := fun u e f o => by
    rw [funext fun q => p2 (u q) (φ _) rfl, w964983.v715206.v526583 _ _ o, ← w191094, mul_eq_zero, or_iff_left (pow_ne_zero _ w322938), (X.ev _).2]
    simp only [w951490]
  have w301920 : Fintype.card (Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3))) ≤ w399838.A 2 w608293 := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  have key := pd A _ R X.dom _ Γ (fun r => (t₀, .inl (I r))) (fun p => ∃ x, w399838.w624951.w767558 D (C.θ M) x ∧ ∃ s : ℂ, ∀ q,
    p q = s * (x q.1 * eval x (P₀ q.2))) (w399838.A 30 w608293) _ P Q (w641148 w774495) (Nat.lt_of_add_one_le (by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)) (by
      have B := w641148 w774495 (j := 9)
      have : w399838.K.w219439 (w399838.K.w407511 B) (C.r M) 0 := ⟨v381367 w574720⟩
      have : w399838.K.w219439 (w399838.K.w407511 B) (C.r 3) 0 := ⟨v381367 w209388⟩
      have : w399838.K.w219439 (w399838.K.w407511 B) w608293 0 := ⟨v381367 le_rfl⟩
      have := (w399838.K.w673381.v376620 (s := w399838.K.w407511 B) w685942).comp
      have := fun j => w399838.K.v921748.w130823 (s := w399838.K.w407511 B) (h1 j).2.1
      exact w399838.K.P.w377051 (w399838.K.w078961 B) (w400815.trans_le (w743159 (by decide))))
    (fun _ ⟨x, m, s, e⟩ s' _ => ⟨x, m, s' * s, fun q => by rw [Pi.smul_apply, e, smul_eq_mul, mul_assoc s']⟩)
    (fun e f o => (w476996 id e f o).trans ⟨?g1, fun H => ?g2⟩) ?w731638 (fun q => ?w969539) (fun q => w109143 (v0 q)) p0 ⟨w042049, w682313⟩
  case g1 =>
    rintro H p ⟨_, ⟨x, m, s', -, rfl⟩, s, e⟩
    rw [show p = (s * s' * s' ^ k * w456816 C i₀ x ^ (k' - 1) / t₁) • fun o => w353116 C k M α (id o) x from funext fun q => by
      rw [e, w406886.w145791 (h1 _).1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff t1]
      change _ = _ * (C.θ M x q.1 * v674267 C k α q.2 x)
      linear_combination -(s * s' * s' ^ k * C.θ M x q.1) * (h1 q.2).2.2 x m, w406886.w145791 o, H x m, mul_zero]
  case g2 =>
    refine fun x m => (w951490 id f x).symm.trans ((w403806 w924829 _ (w233756 (w233756 (w854350 w i₀) (k' - 1)) e).1 _ (aeval (fun o => φ (id o)) f).2
      fun x m => ?_).resolve_left (fun q => pow_ne_zero _ (pow_ne_zero _ h0) (q y h.1)) x m)
    rw [w951490, ← w406886.w145791 o]
    refine H _ ⟨_, ⟨x, m, 1, one_ne_zero, (one_smul _ _).symm⟩, t₁, fun q => ?_⟩
    change w456816 C i₀ x ^ (k' - 1) * (C.θ M x q.1 * v674267 C k α q.2 x) = _
    linear_combination C.θ M x q.1 * (h1 q.2).2.2 x m
  case w731638 =>
    rw [show (Γ ∘ fun r => (t₀, .inl (I r))) = (fun i => e' * τ (t i)) ∘ I from funext fun r => w182631 _ _ (ht _)]
    exact fun q => w797509 X wo w h0 hI he ht (by rw [← w903784, q, map_zero])
  case w969539 =>
    obtain ⟨f, w085608, v⟩ := w234091.w801962.rel w092225 w293545 p d (w964983.v715206.w392110 ch w924829 c)
      (G := fun o => w353116 C k M α (o.elim q fun r => (t₀, .inl (I r)))) fun o => w941228 _
    obtain ⟨n, f', q0, o, u⟩ := E.top w085608
    exact ⟨n, f', q0, o, (w476996 _ n f' o).2 fun x m => u _ (v x m)⟩
  obtain ⟨P', Q', r1, r2, w080042⟩ := key
  rw [w400815] at r1
  exact ⟨_, _, Γ, fun j => (t₀, j), P', Q', ⟨w301920, r1⟩, v0, r2, w182631, w080042⟩
end w581521.w624951.P
