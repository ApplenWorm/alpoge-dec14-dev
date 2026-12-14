import P.M30673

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
variable {t : Fin (C.r 3) → w902096 D} (ht : ∀ i, (t i).1 = w456816 C i) (a : D.v463352 D α) (b : v481252 D α y = y) (ch : w581521.N.w722121) (w092225 : w964983.w388141)
  (w293545 : F.w982208) (pd : w399838.w624951.w978595) {w608293 : ℕ} (J₀ : w094256 C c k w608293 ζ z y α)
include ht a b ch w092225 w293545 pd J₀
theorem w344574 : ∃ ψ, R.Sub ψ (G * v083616 α * B) ∧ ∃ l, l = (G * v083616 α * B).det ^ k ∧ (∀ i (f : w902096 D), f.1 = v728589 α k (w456816 C i) →
    e' * τ f = l • ψ (e' * τ (t i))) ∧ w399838.w123946 (w399838.A 9 w608293) l ∧ l ≠ 0 ∧ ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u u' : Fin (C.r 3) → ι)
    (P : MvPolynomial ι ℂ) (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (Fintype.card ι ≤ w399838.A 2 w608293 ∧ w399838.v071449 (w399838.A 70 w608293) P ∧
      ∀ t r, w399838.v071449 (w399838.A 70 w608293) (Q t r)) ∧
    (∀ t, w399838.w123946 (w399838.A 9 w608293) (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ i, Γ (u i) = e' * τ (t i) ∧ Γ (u' i) = l • ψ (e' * τ (t i))) ∧
    (∀ a t, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (I r)))) ∧
    ∃ J, (∀ r s, w399838.w123946 (w399838.A 72 w608293) (J r s)) ∧ (of fun r s => R.ev (aeval Γ (Q (u' (I r)) s))) = l • J ∧
      J * e721402 R ((fun i => e' * τ (t i)) ∘ I) = e721402 R ((fun i => e' * τ (t i)) ∘ I) * w683382 1 0 (G * v083616 α * B) := by
  obtain ⟨ψ, s1, s2⟩ := X.sub α a b
  obtain ⟨M, -, -, f₁, -⟩ := w476118 c lv wo sl w a
  obtain ⟨ι, _, Γ, u, P, Q, p1, p2, w042049, w182631, w682313⟩ := w151674 X a2 hc ce cn lv w924829 w059456 w858088 wo wz w732350 sl pc hk w g h h0 hI he ht a b ch w092225 w293545 pd J₀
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
  · exact v104270 J₀.sd.1.1 (w109143 (w399838.w060607.w128281 (w727708 ▸ p2 _ : w399838.w123946 (w399838.A 9 w608293) _))) (by
      rw [of_apply, w191094]; exact v751435 J₀.sd.1.1 (up p1.1) (p1.2.2 _ _) fun t => w109143 (p2 t))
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
include w674276 hγ
theorem w411961 (w070244 : w399838.w624951.w878822) (sp : ⨆ μ, Module.End.eigenspace (v083616 α).mulVecLin μ = ⊤) : ∃ (P : w427199 c.N ℂ) (Λ : Fin c.N → ℂ), P.det ≠ 0 ∧
    P⁻¹ * G * v083616 α * (B * P) = diagonal Λ ∧ (∀ a, w399838.w123946 (w399838.A 30 (w399838.A 72 w608293)) (Λ a)) ∧
      ∀ i j, w399838.w123946 (w399838.A 30 (w399838.A 72 w608293)) (e721402 (w910061 R P) ((fun i => e' * τ (t i)) ∘ I) i j) := by
  obtain ⟨ψ, -, l, -, -, -, -, ι, _, Γ, u, u', P, Q, -, p2, -, w182631, -, J, w630743, -, w367541⟩ :=
    w344574 X a2 hc ce cn lv w924829 w059456 w858088 wo wz w732350 sl pc hk w g h h0 hI he ht a b ch w092225 w293545 pd J₀
  obtain ⟨P, Λ, p, w087246, w105579, w358612⟩ := w070244 _ _ J _ _ (w641148 J₀.sd.1.1) (v381367 (by have := J₀.sd.2.2.2; have := w.1; omega)) w630743
    (fun i => by have := w109143 (k := 72) (p2 (u (I i))); rwa [(w182631 _).1] at this) (w797509 X wo w h0 hI he ht) w367541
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
theorem w158397 (li : w399838.w624951.w895011) (kf : w399838.w624951.w225665) {Λ : Fin c.N → ℂ} (d : G * v083616 α * B = diagonal Λ) (w105579 : ∀ a, w399838.w123946 (w399838.A 102 w608293) (Λ a))
    (w358612 : ∀ i j, w399838.w123946 (w399838.A 102 w608293) (e721402 R ((fun i => e' * τ (t i)) ∘ I) i j)) :
    ∃ c ≤ w399838.A 160 w608293, ∀ M, N.w117227 (w871030 (w399838.A 110 w608293)) (R.w515110 (fun i => e' * τ (t i)) M) (2 ^ (M + 2) ^ c) := by
  obtain ⟨ψ, s, l, -, -, l1, w702372, ι, _, Γ, u, u', P, Q, p1, p2, w042049, w182631, w682313, J, -, w630743, w367541⟩ :=
    w344574 X a2 hc ce cn lv w924829 w059456 w858088 wo wz w732350 sl pc hk w g h h0 hI he ht a b ch w092225 w293545 pd J₀
  have v : ∀ i, O.valuation (Λ i) = γ := fun i => w944868 X a b hγ (ξ := Pi.single i 1) (by simp) (by
    rw [d, diagonal_mulVec_single, ← Pi.single_smul]; rfl)
  rw [d] at s w367541
  have w774495 := J₀.sd.1.1
  obtain ⟨w456038, -, w475049, -⟩ := kf _ (w641148 w774495 (j := 110))
  have w617143 := p1.1
  have w020316 : c.N ≤ w608293 := by have := J₀.sd.2.2.2; omega
  obtain ⟨m, f, H⟩ := li A _ R ι _ Γ (u ∘ I) (u' ∘ I) P Q l Λ _ (w399838.A 120 w608293) _ (w641148 w774495) (w456038.up (w400815.trans_le (w743159 (by decide))))
    (by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
    (Nat.factorial_pos _) (w399838.w693945.w249014 w774495 (w399838.w693945.ad w774495 (w743159 (by decide)) (w220534 w774495 (by decide)))) ⟨up p1.2.1.1, fun t r => up (p1.2.2 t r).1⟩
    (fun ν => ⟨w475049 _ (w109143 (p1.2.1.2 ν)), fun t r => w475049 _ (w109143 ((p1.2.2 t r).2 ν))⟩) (w475049 _ (w109143 l1)) (fun i => ⟨w475049 _ (w109143 (w105579 i)), fun r => by
    rw [Function.comp_apply, (w182631 _).1]; exact w475049 _ (w109143 (w358612 r i.succ))⟩) (fun t => w475049 _ (w109143 (p2 t))) w042049 w682313 (fun w r => by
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
  exact ⟨m, f.trans_eq w400815, fun M => (H M).imp fun _ q => ⟨q.1, q.2.1, fun x ⟨i, w, n, e⟩ => q.2.2 x ⟨u i, w, n, (w182631 i).1.symm ▸ e⟩⟩⟩
omit X w g h h0 hI he ht a b J₀ w674276 hγ in
theorem w650477 (ex : w051868) (w070244 : w399838.w624951.w878822) (li : w399838.w624951.w895011) (sz : w399838.w624951.w159975) (kf : w399838.w624951.w225665) : w399838.w624951.w332746 :=
    fun D C c k w w608293 ζ z y g₀ J₀ => by
  classical
  have g := J₀.w942977.1
  have h := J₀.sd.2.1.1
  have w774495 := J₀.sd.1.1
  obtain ⟨w617143, w020316, w209388⟩ : c.N ≤ w608293 ∧ k ≤ w608293 ∧ C.r 3 ≤ w608293 := by have := J₀.sd.2.2.2; omega
  obtain ⟨A, _, _, R₀, τ, e, B₀, G₀, x1, w838305, w862646, w023185, w330657, w291764, w252284, w736149⟩ := ex D c y h.1
  have X₀ : w213904 c y R₀ τ e B₀ G₀ 1 :=
    ⟨x1, w838305, ⟨w862646, w023185⟩, ⟨w330657, one_ne_zero⟩, w291764, fun k f w q => (one_smul _ _).trans (w252284 k f w q), w736149⟩
  have w277002 := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₀, h0⟩ : ∃ i, w456816 C i y ≠ 0 := Function.ne_iff.1 (w277002.model.ne y h.1)
  obtain ⟨I, hI⟩ : ∃ I, v778588 c (v401834 C 3 ∘ I) y ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl w277002 c y h.1).2
  obtain ⟨t, ht⟩ : ∃ t : _ → w902096 D, ∀ i, (t i).1 = w456816 C i := ⟨fun i => ⟨w456816 C i, w277002.w499379 i⟩, fun _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e', e' = (R₀.ev e ^ k * w456816 C i₀ y)⁻¹ • e ^ k := ⟨_, rfl⟩
  obtain ⟨a₀, b₀, sp, O, γ, w674276, hγ⟩ := J₀.w962180
  obtain ⟨P, Λ, p, w087246, w105579, w358612⟩ := w411961 X₀ a2 hc ce cn lv w924829 w059456 w858088 wo wz w732350 sl pc hk w g h h0 hI he ht a₀ b₀ ch w092225 w293545 pd J₀ w674276 hγ w070244 sp
  rw [w400815] at w105579 w358612
  have X := X₀.w910061 p
  replace he : e' = ((w910061 R₀ P).ev e ^ k * w456816 C i₀ y)⁻¹ • e ^ k := he
  generalize w910061 R₀ P = R, B₀ * P = B, P⁻¹ * G₀ = G, P.det * 1 = ν at X he w087246 w358612
  obtain ⟨c₁, f₁, H₁⟩ := w158397 X a2 hc ce cn lv w924829 w059456 w858088 wo wz w732350 sl pc hk w g h h0 hI he ht a₀ b₀ ch w092225 w293545 pd J₀ w674276 hγ li kf w087246 w105579 w358612
  have w492572 := w797509 X wo w h0 hI he ht
  have e0 := X.ne.1
  have w095620 := X.ne.2
  have PD : ∀ α, D.v463352 D α → v481252 D α y = y → ∃ ψ, R.Sub ψ (G * v083616 α * B) ∧ ∀ i (f : w902096 D), f.1 = v728589 α k (w456816 C i) →
      e' * τ f = (G * v083616 α * B).det ^ k • ψ (e' * τ (t i)) := fun α a b => by
    obtain ⟨ψ, s, l, rfl, q, -⟩ := w516934 X a2 hc ce cn lv w924829 w059456 w858088 wo wz w732350 sl pc hk w g h h0 hI he ht a b
    exact ⟨ψ, s, q⟩
  choose ψ s1 s2 using PD
  obtain ⟨n, hn⟩ : ∃ n, n = (R.ev e ^ k * w456816 C i₀ y)⁻¹ := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ inv_ne_zero (mul_ne_zero (pow_ne_zero _ e0) h0)
  obtain ⟨z', hz⟩ : ∃ z', z' = z * n ^ ((c.N + 1) * k + 1) / (n ^ (c.N + 1) * ν) ^ k := ⟨_, rfl⟩
  have az : w399838.w123946 (w399838.A 110 w608293) z' := by
    obtain ⟨Q, w802905, w538570, w179563⟩ := J₀.w942977.2.2 I
    obtain ⟨M, k', -, -, -, -, -, -, -, w244168, -⟩ := J₀.w978985
    have a1 : w399838.w123946 (w399838.A 9 w608293) (z * v778588 c (w456816 C ∘ I) y ^ k / w456816 C i₀ y ^ ((c.N + 1) * k + 1)) := by
      rw [w179563 y h.1, div_eq_inv_mul, ← inv_pow, ← w406886.w145791 w802905]
      exact v751435 w774495 ((Fintype.card_fin _).trans_le (v381367 w209388)) ⟨w802905.totalDegree_le.trans (by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun ν => v604374 (w538570 ν)⟩
        fun i => w109143 (j := 1) (by have := v754230 w774495 w244168 i i₀; rw [div_eq_inv_mul] at this; exact this)
    have := v104270 w774495 (w109143 (k := 109) a1) (w109143 (w399838.w060607.w128281 (v644959 w774495 (w156992 w774495 ((Fintype.card_fin _).trans_le (by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)) w358612) (v381367 w020316))))
    rw [w371869 X wo w he ht, ← hn] at this
    convert this using 1
    replace hI : v778588 c (w456816 C ∘ I) y ≠ 0 := hI
    change _ = _ * ((_ * (_ * v778588 c (w456816 C ∘ I) y)) ^ k)⁻¹
    have w310890 := mul_ne_zero (pow_ne_zero (c.N + 1) n0) w095620
    generalize n ^ (c.N + 1) * ν = μ, (c.N + 1) * k + 1 = j at hz w310890 ⊢
    rw [hz, hn, inv_pow]
    simp only [mul_pow, ← pow_mul, mul_comm j k]
    field_simp
  rw [← hn] at he
  obtain ⟨w456038, -, w475049, -⟩ := kf _ (w641148 w774495 (j := 110))
  have w303567 : w871030 w608293 ≤ w871030 (w399838.A 110 w608293) := w399838.w624951.w837111 (v381367 le_rfl)
  replace w475049 := w475049 _ az
  have m0 := Nat.factorial_pos (w399838.A 110 w608293 + 1)
  have m1 : (w399838.A 110 w608293 + 1).factorial ≤ w399838.A 112 w608293 := w399838.w693945.w249014 w774495 (w399838.w693945.ad w774495 le_rfl (w220534 w774495 (by decide)))
  replace w456038 : w261621 _ (w399838.A 250 w608293) := w456038.up (w400815.trans_le (w743159 (by decide)))
  generalize (w399838.A 110 w608293 + 1).factorial = m, w871030 (w399838.A 110 w608293) = K at w456038 w475049 w303567 m0 m1 H₁
  obtain ⟨c₂, f₂, H₂⟩ := sz w608293 K c.N k w774495 (by have := J₀.sd.2.2.2; omega)
  obtain ⟨c₀, f₀, H₀⟩ : ∃ c₀ ≤ w399838.A 250 w608293, w086616 c₀ fun W => (W + (2 * W ^ c₁ + m)) ^ c₂ :=
    ⟨(1 + (2 + 1 * c₁ + m + 1) + 1) * c₂, by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, (w086616.v011996.add (((w086616.const 2).mul (w086616.v011996.pow c₁)).add (.const m))).pow c₂⟩
  refine ⟨A, inferInstance, inferInstance, R, τ, e', K, c₀, t, X.dom, X.loc, fun q => ?_, ⟨w456038, f₀⟩, fun f => (X.ev f).2, ht,
    ⟨I, (w903784 R _).trans_ne w492572⟩, fun q M p => ?_⟩
  · have := congrArg R.ev (he.symm.trans q)
    rw [map_smul, map_pow, map_zero] at this
    exact mul_ne_zero n0 (pow_ne_zero _ e0) this
  obtain ⟨d₁, p₁, b₁, j₁⟩ := w689697 (H₁ (M + 1))
  have pp : 0 < d₁ * (q * m) := by positivity
  obtain ⟨d, u1, w780697, w991243⟩ := H₂ A R _ {α // w802580 D q α ∧ v481252 D α y = y ∧ w399838.w624951.v593690 (w871030 w608293) q g₀ α} (fun i => e' * τ (t i)) (fun α => ψ α α.2.1.1 α.2.2.1)
    (fun α => G * v083616 α.1 * B) z' M (2 * (M + q + 2) ^ c₁ + (q + m)) (fun α => s1 _ _ _) (w519644 pp (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (b₁.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
        (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)) (by
      rintro x (o | rfl | ⟨α, r, s, rfl⟩)
      · exact (j₁ x o).up (dvd_mul_right _ _) pp
      · exact w224615.up w475049 ⟨d₁ * q, by ring⟩ pp
      obtain ⟨l, l1, w079641⟩ := α.2.2.2.up w303567 (B *ᵥ Pi.single s 1) (Λ s) (by
        rw [mulVec_mulVec, (X.w731930 a₀ b₀).2.1, w087246, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul]; rfl)
      have : (G * v083616 α.1 * B) *ᵥ Pi.single s 1 = l • Pi.single s 1 := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, w079641, mulVec_smul, mulVec_mulVec, X.gb.1, one_mulVec]
      rw [show (G * v083616 α.1 * B) r s = l * (Pi.single s 1 : _ → ℂ) r from (congrFun (mulVec_single_one _ s) r).symm.trans (congrFun this r),
        Pi.single_apply]
      split_ifs
      · exact (mul_one l).symm ▸ w224615.up l1 ⟨d₁ * m, by ring⟩ pp
      · exact (mul_zero l).symm ▸ w592270))
  have le : (2 : ℝ) ^ (M + (2 * (M + q + 2) ^ c₁ + (q + m)) + 2) ^ c₂ ≤ 2 ^ (M + q + 2) ^ c₀ :=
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
    ((congrArg (Function.update _ _) (s2 α w802905.1 w538570.1 a.2.2 ⟨_, (f₂ a.2.2).1⟩ rfl).symm).trans
      (Function.comp_update (fun f => e' * τ f) (t ∘ a.1) _ _).symm)).trans e1) e2).symm
  change e' ^ ((c.N + 1) * k + 1) * τ (z • (w₁ * w₂ ^ (k - 1))) = _
  generalize (c.N + 1) * k + 1 = j at hz ⊢
  rw [he, smul_pow, ← pow_mul, w766485 w.1, smul_pow, smul_mul_smul_comm, ← pow_succ', Nat.sub_add_cancel w.1, smul_smul, hz,
    div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) w095620)), map_smul, smul_mul_smul_comm, mul_comm z, map_mul, map_pow]
  exact congrArg _ (by ring)
end w581521.w624951.P
