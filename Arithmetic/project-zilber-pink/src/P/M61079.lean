import P.M50232

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w786757
open Matrix w581521.L w581521.w476069 w380013 w380013.K w380013.A Complex
open w581521.LT.A hiding v083616 w501138 w728465 w865829 
open w692049 (w555103)
open v011509 (v157470 w150603)
open w933418 (v083616 v159054 w940399 w846758)
open w399838.w476069 (w906098 w815227 w790953 w355025 w203297 w627286 w270374 w804253 w268344 w994429)
theorem _root_.w399838.w476069.w368920 (w : w460388) : w399838.w476069.w761373 (w399838.w476069.w353565 · 32) w252930 rfl := fun D C g w996693 R₀ w202717 => by
  have hT := w906098 w202717.1
  choose b hb using g.hH.1.base.1
  have u1 : ∀ (t : Fin g.l → _) Q Q', (w125289 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → (w125289 g.H g.H₀ Q' ∧ ∀ j, Q' (b j) (t j) = 1) → Q = Q' :=
    fun t Q Q' a a' => a.1.v584265 a'.1 hb a.2 a'.2
  have w780697 : ∀ (t : Fin g.l → _) Q (σ : w509195), (w125289 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → w125289 g.H g.H₀ (Q.map σ) ∧ ∀ j, Q.map σ (b j) (t j) = 1 :=
    fun t Q σ a => ⟨a.1.map σ, fun j => (congrArg σ (a.2 j)).trans (map_one σ)⟩
  obtain ⟨c₁, _, h₁⟩ := w355025 w (fun (t : Fin g.l → _) Q => w125289 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) fun t Q a =>
    w804253 w202717.v115716 w202717.2.2.1 hT.1 a.1 hb a.2
  obtain ⟨c₂, _, h₂⟩ := w355025 w (fun (t : Fin g.l → _) (S : Matrix (Fin D.n) (Fin g.s.N) ℂ) =>
      ∃ Q, (w125289 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) ∧ Q * S = 1 ∧ w688233 g.H₀.L (S * Q))
    fun t S ⟨Q, a, c, d⟩ => w268344 w202717.2.2.1 hT.1 a.1 (w804253 w202717.v115716 w202717.2.2.1 hT.1 a.1 hb a.2) c d
  obtain ⟨c₃, _ : c₃ ≤ w399838.w476069.w353565 R₀ 31, -, h₃⟩ := w399838.w476069.w628094 w D C g w996693 R₀ w202717
  refine ⟨c₁ + c₂ + c₃ + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT w202717
  refine And.right (a := True) ⟨trivial, fun p _ e u l => ?_⟩
  have s : v568754 e := ⟨w, w551679 D C e.tow837581, (h₃ p e u (by omega)).1⟩
  subst u
  obtain ⟨-, -, -, -, ⟨i, ci, -⟩, -⟩ := e.w883369.w602365
  obtain ⟨a, ha, x, E, on⟩ := e.w369873.cover 1 D.y₀ (Nat.coprime_one_left p) ⟨i, ci⟩
  obtain ⟨g, g1, f, q, t, ht⟩ := s.d.w086941 w336384 ((w826993 (s := e.tow681938)).1 (a.fr x _ E on).2.1) hb
  obtain ⟨Q, hQ⟩ := h₁ p e.toLoc (by omega) t _ ⟨q, ht⟩
  obtain ⟨S', e1, cd⟩ := q.v762676
  obtain ⟨S, rfl⟩ := h₂ p e.toLoc (by omega) t S' ⟨_, ⟨q, ht⟩, e1, cd⟩
  obtain ⟨P, P', p1, p2⟩ := s.P
  have hF : w364621 e (Q * P') = g * E := by rw [w014189, p2, show w364621 e Q = _ from hQ, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
  have sF := u1 t _ _ (w780697 t _ e.v.σ ⟨q, ht⟩) ⟨q, ht⟩
  obtain ⟨g', g2, e2⟩ := v011509.w086024 (w507285 e.hH.1).1.tow161820 g1
  have hE : E = g' * w364621 e (Q * P') := by rw [hF, ← Matrix.mul_assoc, mul_eq_one_comm.1 e2, Matrix.one_mul]
  rw [← hF] at f q e1 cd sF
  refine ⟨Q * P', ?_⟩
  clear hF hQ ht h₁ h₂ h₃ u1 w780697
  generalize Q * P' = F at *
  obtain ⟨V, w454046⟩ := q.w454046
  obtain ⟨dl, ν', u', w102650, mu⟩ := s.v665522 f q w454046
  refine ⟨⟨w826993.2 f, w663732 ?_, fun a m => s.d.w092300 q (M.w318149 (w663332 m))⟩, ⟨P * S, w663732 ?_, fun d α hk => ?_⟩, fun L a' m x y E' o => ?_, dl,
    fun N τ ⟨h, t, hk, m, z⟩ => ?_, fun N ν w236842 => ?_⟩
  · rw [Matrix.map_mul, s.v458770.1] at sF
    rw [← Matrix.mul_one (w364621 e F), ← s.d.r, ← Matrix.mul_assoc, ← sF, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
    exact Matrix.ext fun i j => w411702 _ _
  · rw [w014189, w014189, p1, ← Matrix.mul_assoc]
    exact e1.trans (Matrix.map_one _ (map_zero (w665339 e.toLoc)) (map_one (w665339 e.toLoc))).symm
  · have c := cd.w391106 s.d.v858588 s.d.r
    rw [mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, s.d.r, Matrix.mul_one, ← Matrix.mul_assoc] at c
    rw [w014189, w014189, p1]
    rw [Matrix.mul_assoc] at e1
    change Commute _ (e.P₀ * S.map (w665339 e.toLoc) * w364621 e F)
    generalize e.P₀ * S.map (w665339 e.toLoc) = T at *
    have k : ∀ d β, w940399 D D d β → T * w364621 e F * v083616 β * (T * w364621 e F) = T * w364621 e F * v083616 β := fun d β hk => ext_iff_mulVec.2 fun x => by
      have := (f.ker _).2 (w416793 hk ((f.ker ((T * w364621 e F) *ᵥ x - x)).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e1, Matrix.one_mul, sub_self])))
      rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
      simp only [← mulVec_mulVec] at this ⊢
      rw [this]
    have w456038 := k _ _ (w089934 one_pos)
    have w475049 := k _ _ hk
    have w303567 := k _ _ (w991288 hk)
    rw [w501138, mul_one] at w456038
    generalize T * w364621 e F = π at *
    have := w688233.v665726 (w084195 D.mem) (fun y => (c.w391106 (w018430 hk) (w233892 hk) y).sub_left (c y)) (by
      linear_combination (norm := noncomm_ring) v083616 α * π * w625542 hk * π * v083616 α⁻¹ + v083616 α * w456038 * v083616 α⁻¹ - v083616 α * w303567 - w475049 * v083616 α⁻¹ - π * w233892 hk + w456038)
    change v083616 α * π = π * v083616 α
    linear_combination (norm := noncomm_ring) this * v083616 α - v083616 α * π * w625542 hk
  · obtain ⟨g₂, w066881, rfl⟩ := e.w369873.w857745 _ _ a ha a' m _ _ _ _ _ _ on o
    exact ⟨_, mul_mem w066881 g2, by rw [Matrix.mul_assoc, ← hE]⟩
  · obtain ⟨ν, u, dg⟩ := s.v201174 hk t.2.1
    have w236842 : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ N := fun i => let ⟨j, a⟩ := q.row i; w454046.v580090 a ν ▸ s.w236842 dg hk j
    obtain ⟨t', t1, t2⟩ := dg.fin w454046 s.d.un w102650 mu w236842
    exact ⟨s.v187697 dg t (M.w156161 ▸ m) z, _, t', t1, w236842, t2⟩
  · obtain ⟨w366876, rfl, z, y, co, z'⟩ := q.lift w454046 ν
    have m := (s.d.w133764 _).2 (neg_mem co.1)
    obtain ⟨τ, t⟩ := e.w883369.w617739 _ (M.w156161 ▸ m) fun x l o a => by
      obtain ⟨j, r⟩ := Function.ne_iff.1 (show e.P₀⁻¹ *ᵥ x ≠ 0 from fun r => o (by rw [← s.d.w830936 x, r, mulVec_zero]))
      have := congrFun (congrArg (e.P₀⁻¹ *ᵥ ·) a) j
      simp only [← w532108, s.d.v858588.v308409 s.d.r _ _, s.d.v836415, w002704 (neg_mem co.1), mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
      exact ⟨_, by rw [← mul_right_cancel₀ r this, map_neg, co.2, ← Int.cast_neg]⟩
    obtain ⟨j, hk⟩ := t.1
    obtain ⟨ν, u, dg⟩ := s.v201174 hk t.2.1
    obtain rfl : ν = w366876 := w719078 s.d.σ fun j => (s.val dg t m (by rw [s.d.v836415, map_neg, co.2, ← Int.cast_neg])).trans (neg_neg _)
    obtain ⟨t', t1, t2⟩ := dg.fin w454046 s.d.un w102650 mu w236842
    refine ⟨τ, t', t1, ⟨_, t, s.v475459 dg hk fun j => ?_, M.w156161 ▸ m, fun x a => ?_⟩, t2⟩
    · by_cases! o : ∃ i, (w364621 e F * e.P₀) i j ≠ 0
      · exact o.elim fun i a => w454046.v580090 a ν ▸ w236842 i
      · rw [z j (funext fun i => by simpa using o i)]; simp
    · rw [← s.d.w830936 x, ← w532108, ← s.d.v858588, map_neg, LinearMap.neg_apply, z' _ (by rw [← mulVec_mulVec, s.d.w830936, (f.ker x).2 a]), neg_zero, mulVec_zero]
end w581521.w556393.w786757
namespace w581521.w556393.w786757
open Matrix w581521.L w581521.w476069 w380013 w380013.K w380013.A Complex IsLocalRing Filter
open w581521.LT.A hiding v083616 w501138 w728465 w865829 
open w692049 (w555103)
open v011509 (v157470 w150603)
open w933418 (v083616 v159054 w940399 w846758)
open w399838.w476069 (w906098 w815227 w790953 w355025 w203297 w627286 w270374 w804253 w268344 w994429)
theorem _root_.w399838.w476069.w894740 (w : w460388) : w399838.w476069.w761373 (w399838.w476069.w353565 · 33) w794137 rfl := fun D C g w996693 R₀ w202717 => by
  have hT := w906098 w202717.1
  have w788783 := w570399.w818208 w
  have w794211 := w570399.w195050 v150566
  have w302158 := w786757.w996693
  have rk := w200720 v150566
  classical
  have d := w551679 D C g
  choose! op m ν hc using fun o (f : g.H₀.wt o ≠ 0) => d.σ.w672810 f
  choose h hh using fun o => v819051 d.σ (ν o)
  obtain ⟨c₁, _, h₁⟩ := w355025 w (fun (J : Finset _) π => w688233 g.H.L π ∧ ∀ i, g.H.wt i ≠ 0 → π *ᵥ w779527 i = if i ∈ J then w779527 i else 0)
    fun J π a => w994429 w202717.v115716 hT.1 g.hH.1 a.1 a.2
  obtain ⟨c₂, _ : c₂ ≤ w399838.w476069.w353565 R₀ 31, -, h₂⟩ := w399838.w476069.w628094 w D C g w996693 R₀ w202717
  obtain ⟨c₃, _ : c₃ ≤ w399838.w476069.w353565 R₀ 32, -, h₃⟩ := w399838.w476069.w225675 w D C g w996693 R₀ w202717
  obtain ⟨ν₁, c₄, _, h₄⟩ := w270374 w202717.2.2.1 hT.1 d.σ hc
  obtain ⟨w319233, _, -, h₅, -⟩ := w815227 d.σ w202717.2.2.1 hT.1
  refine ⟨c₁ + c₂ + c₃ + c₄ + w319233 + 8, by beta_reduce; omega, by omega, ?_⟩
  clear hT w202717
  refine And.right (a := True) ⟨trivial, fun p _ e u l F w368920 i f w357546 => ?_⟩
  obtain ⟨a1, a2⟩ := h₂ p e u (by omega)
  have nm : w536022 e := h₃ p e u (by omega)
  subst u
  have t : v568754 e := ⟨w, d, a1⟩
  replace d := t.d
  replace h₄ := fun a b => h₄ a b _ p e.v.hp.1 (by omega) (w231730 w e.toLoc)
  have fr := (w826993 (s := e.tow681938)).1 w368920.fr.1
  have q := d.w927492 fr w368920.fr.2.2
  obtain ⟨V, w454046⟩ := q.w454046
  obtain ⟨k, a₀⟩ := q.row i
  have f₀ := q.w369883 a₀ f
  obtain ⟨s, r, w076561, w557745⟩ := d.w059429 (fun o f => (w302158 D _ _ _ _ w996693 d o f).2) ⟨d.σ, hc, hh, by simp, by simp⟩ f₀
  obtain ⟨⟨σ₁, w597550⟩, W, w247127, w187560, w850106⟩ := w302158 D _ _ _ _ w996693 d k f₀
  obtain ⟨k₁, r₁⟩ := d.w402764 σ₁ k
  have f₁ := (d.sj σ₁).w312908 r₁ f₀
  obtain ⟨T, w928543, hT⟩ := rk D _ _ _ _ s op m ν h k₁ d r f₁ (fun z => w597550 (by rw [d.w801719 r₁ f₀, map_smul, z, smul_zero])) fun a =>
    (w557745 a).trans ⟨fun ⟨_, u⟩ => ⟨_, d.w894178 u (d.w349797 r₁ f₀) f₁⟩, fun ⟨_, u⟩ => ⟨_, d.w894178 u r₁ f₀⟩⟩
  obtain ⟨π, cd, w553975, w358770, w716309⟩ := w314679 (w451517 e.hH.1) (W := W.map (w364621 e F).mulVecLin) (by
    rintro x _ ⟨y, u, rfl⟩
    obtain ⟨x, rfl⟩ := fr.w020667 x
    exact ⟨_, w247127 x y u, fr.lm x y⟩)
  obtain ⟨π, rfl⟩ := h₁ p e.toLoc (by omega) (Finset.univ.filter fun j => π *ᵥ w779527 j = w779527 j) π ⟨cd, fun j u => by
    split_ifs with a
    · exact (Finset.mem_filter.1 a).2
    have b := w358770 _ (w553975 (w779527 j))
    conv_lhs at b => rw [cd.v345744 e.hH.1 u, mulVec_smul]
    exact by_contra fun z => a (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [cd.v345744 e.hH.1 u, smul_left_injective ℂ z (b.trans (one_smul _ _).symm), one_smul]⟩)⟩
  have w855738 : ∀ j a, w665339 e.toLoc ((π *ᵥ Pi.single j 1) a) = (π.map (w665339 e.toLoc) *ᵥ w779527 j) a := fun j a => by simp
  have w249014 : w609625 e.H π i := ⟨w663732 ((w014189 _ _).trans (ext_iff_mulVec.2 fun x => (mulVec_mulVec _ _ _).symm.trans (w358770 _ (w553975 x)))),
    fun y => w663732 (by
      rw [w014189, w014189, show w364621 e (ad e.H.L e.W y) = ad e.H.L ℂ (w665339 e.toLoc ∘ y) from Matrix.ext fun a b =>
        show w665339 e.toLoc _ = _ by simp [ad, Matrix.sum_apply]]
      exact (cd _).eq), funext fun a => w316243 e.toLoc (by
        rw [w855738, w358770 _ ((Submodule.smul_mem_iff _ a₀).1 ⟨_, w187560, (mulVec_mulVec _ _ _).trans (q.v345744 a₀ f)⟩)]
        by_cases b : a = i <;> simp [b])⟩
  obtain ⟨w183258, w617143, w020316⟩ := (w788783.2 p e.toLoc (by omega)).2.2
  obtain ⟨two, w731930⟩ := (residue_ne_zero_iff_isUnit (2 : e.W)).1 (by
    simpa [map_ofNat] using w751526 e.v.hp.1 (w231730 w e.toLoc) two_ne_zero (by omega))
  have w283547 : ∀ (j : ℤ), residue e.W (two ^ j).1 = 2 ^ j ∧ e.w836620 (two ^ j).1 = (two ^ j).1 := fun j =>
    ⟨by rw [← map_ofNat (residue e.W) 2, ← w731930]; exact (congrArg Units.val (map_zpow (Units.map (residue e.W : e.W →* ResidueField e.W)) two j)).trans
          (Units.val_zpow_eq_zpow_val _ _),
      congrArg Units.val ((map_zpow (Units.map (e.w836620 : e.W →* e.W)) two j).trans (congrArg (· ^ j) (Units.ext (by simp [w731930, map_ofNat]))))⟩
  obtain ⟨y, w362432, g, g1, ζ, ε, w223984, y2, e1, e2⟩ := t.v918387 r w557745 w076561 w788783 (by omega) (fun o u => (h₅ (r.w255345 o (r.w022064 o u))).trans_lt (by omega))
    (fun o => if o = k then w183258 else two ^ (e.H₀.wt o ⬝ᵥ ν₁)) (fun o => if o = k then -1 else 1) (fun o u => by
      split_ifs
      · exact ⟨by simpa using w617143, fun z => ((w020316 4 fun a => by have := Int.le_of_dvd four_pos a; omega).map (residue e.W)).ne_zero (by
          simp [zpow_ofNat, z])⟩
      have : w743629 e.H₀ ν (o, op o, ∅, 1) = (4 : ℤ) • e.H₀.wt o := by rw [w743629, (r.w255345 o (r.w022064 o u)).v480196, Finset.sum_empty]; module
      exact ⟨by simpa using (w283547 _).2, fun z => h₄ _ (this ▸ smul_ne_zero four_ne_zero (r.w022064 o u)) (by
        rw [← z, (w283547 _).1, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]; exact congrArg _ (this ▸ smul_dotProduct _ _ _))⟩) a2
  obtain ⟨θ₁, u₁, -, w747348, w583709, w462446, w810668, w623347, -⟩ := t.w456816 r w557745 w076561 hT nm (w366876 := (2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) (fun a σ u => by
    obtain ⟨o, v, b⟩ := (w557745 a).2 ⟨σ, u⟩
    have : e.H₀.wt o ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) = 0 := by
      rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single_of_mem o v fun o' a b => by rw [dotProduct_smul, r.v580090 v a b.symm, smul_zero],
        dotProduct_smul, dotProduct_smul, (r.w255345 o (r.w022064 o v)).two, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    rcases b with rfl | rfl
    exacts [this, by rw [(r.w255345 o (r.w022064 o v)).v480196, neg_dotProduct, this, neg_zero]]) (b := two) (by simp [w731930, map_ofNat])
  obtain ⟨s1, s2, w624511⟩ := v709014 w e.toLoc r w076561 (by omega) h₄ (ε := ε) (ζ := ζ) w583709 (fun v => ((w045275 w e.toLoc).2 (w462446 v)).trans (w283547 _).1) w810668 w020316
    (fun o u b => by simpa [b, (w283547 _).1] using e1 o u) (by simpa using e1 k w076561)
  have γ := (w507285 d.σ).1
  obtain ⟨g', g2, gg⟩ := v011509.w340419 γ.tow161820 g1
  have le : U e.H₀ e.w.V.toSubring {v | ∃ a σ, w287700 e.P₀ σ a k ∧ e.H₀.wt a = v} ≤ G e.H₀ ⊤ e.w.V.toSubring :=
    w185369 fun i a _ _ c => w808477 a (AddSubgroup.mem_top _) c
  have lm := d.v858588.mul (w842970.2 (γ.w667625 (le g1)).2)
  have pp : e.P₀ * g * (g' * e.P₀⁻¹) = 1 := v011509.w962140 d.r gg
  have w296076 := mul_eq_one_comm.1 pp
  have w425014 := fun σ => v343061 r lm pp (fun o => Units.map (w665339 e.toLoc : e.W →* ℂ) (ζ o)) fun o u => by simpa using e2 σ o u
  rw [show diagonal _ = w364621 e (w150603 e.H₀ fun j => ∏ o ∈ s, ζ o ^ ν o j) by
    rw [w983316, w150603]; simp only [map_prod, map_zpow, w782656]] at w425014
  have ra' : ∀ σ : w509195, (e.P₀ * g * w364621 e (w150603 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹)).map σ =
      e.P₀ * g * w364621 e (w150603 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹) := fun σ => by
    rw [← v011509.w119666, w014189, ← mul_assoc (_ * g), mul_assoc _ g, ← (w623347 g g1).eq, ← mul_assoc e.P₀, ← w747348, mul_assoc (v083616 θ₁), mul_assoc (v083616 θ₁),
      mul_assoc (v083616 θ₁), Matrix.map_mul, w425014, show (v083616 θ₁).map σ = v083616 θ₁ from Matrix.ext fun i j => map_ratCast σ (θ₁ i j)]
  generalize (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u at *
  have c := t.w536605 (A := e.w.V.toSubring) (w309189 e.toLoc)
  have w399631 : IsUnit (2 : e.w.V.toSubring) := map_ofNat e.ι 2 ▸ (w731930 ▸ two.isUnit).map e.ι
  have en : ∀ u i j, (e.P₀ * g * w364621 e (w150603 e.H₀ u) * (g' * e.P₀⁻¹)) i j ∈ e.w.V.toSubring := fun u =>
    w138027 (w138027 (w138027 c.1 (w740360 w399631 (le g1))) fun _ _ => w309189 e.toLoc _) (w138027 (w740360 w399631 (le g2)) c.2)
  obtain ⟨θ', t1, t2, w823203⟩ := w794211 D p e.w _ _ y w362432 e.v.hp.1 (w842970.1 ((lm.mul (w842970.2 (w983316 e.H₀ u ▸ v011509.w713257 _))).mul (lm.v308409 pp))) (by
    rw [mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), w296076, one_mul, ← mul_assoc (w364621 e _), ← w014189, v011509.w798973,
      show w364621 e (1 : w427199 D.n e.W) = 1 from map_one (w665339 e.toLoc).mapMatrix, one_mul, pp]) ra' (by
    rw [w223984, mulVec_mulVec _ e.P₀, ← mulVec_mulVec _ _ (g' * _), mulVec_mulVec _ (g' * _), w296076, one_mulVec, ← mulVec_mulVec, w983316,
      w661288 (d.w032096 (M.w318149 e.w641148.1.2.2))]) fun i j => ⟨en u i j, en u⁻¹ i j⟩
  obtain ⟨g₀, w731638, w969539⟩ := q.w008801 (w185369 (fun i a b _ _ => w676317 a b (Subring.mem_top _)) g2)
  have w120277 : g₀ * w364621 e F = w364621 e F * (e.P₀ * (g' * e.P₀⁻¹)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, w969539, Matrix.mul_assoc, Matrix.mul_assoc, d.r, Matrix.mul_one]
  have w514042 : ∀ u, w364621 e F * e.P₀ * w364621 e (w150603 e.H₀ u) = w364621 e (w150603 e.H fun k => v157470 u (V k)) * (w364621 e F * e.P₀) := fun u => by
    rw [w983316, w983316, w454046.w150603]
    exact congrArg (w150603 e.H · * _) (funext fun k => Units.ext (w224853 _ _ _).symm)
  obtain ⟨i', m', ν', ci⟩ := e.hH.1.w672810 f
  clear h₁ h₂ h₃ h₄ a1 a2 e1 e2 w425014 ra' en c w747348 w583709 w462446 w810668 w623347 w283547 hc hh
  refine ⟨T, θ', fun j => (v157470 u (e.H.wt j ᵥ* V)).1, π, y, ⟨w362432, w990276.2 fun φ => ?_⟩, g₀, w731638, w928543, w249014, ⟨t2, w823203, w826993.2 (fr.w391106 ((w507285 e.hH.1).1.w667625 w731638)
    (w842970.1 (lm.mul (d.v858588.v308409 d.r))) (by rw [mul_assoc, ← mul_assoc _ e.P₀, d.w384715, one_mul, pp]) (by simp only [w223984, ← mulVec_mulVec]) w120277), ?_,
      fun a b ne => ?_, fun a z => by simp [z, v011509.w378349], fun a => ?_⟩, ⟨i, w249014, by simpa only [← w454046 i k a₀] using w624511⟩, fun ν₂ b w595371 w582664 => ?_⟩
  · convert w101330.1 (hT ▸ y2) (φ.comp (reLm.restrictScalars ℚ)) using 1
    exact funext fun j => by simp [v337716]
  · rw [w120277, t1, Matrix.mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), w296076, one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w514042]
    simp only [w150603, w886156, Matrix.mul_assoc]
  · obtain ⟨a', x1⟩ := q.row a
    obtain ⟨b', w838305⟩ := q.row b
    simpa only [← w454046 _ _ x1, ← w454046 _ _ w838305] using s2 a' b' fun z => ne (q.w303202 x1 w838305 z)
  · obtain ⟨b, x1⟩ := e.hH.1.w848984 ci ⟨a, rfl⟩
    refine ⟨b, ?_, Fin.ext (Int.natCast_inj.1 ?_)⟩
    · beta_reduce
      rw [s1, x1, w224420, sub_vecMul, smul_vecMul, ← w454046 i k a₀, ← dotProduct_mulVec, q.w511153 w454046 a₀ ci (r.w255345 k f₀)]
    · rw [← e.hH.2.2, ← e.hH.2.2, x1, w851902, w357546, mul_zero, sub_zero]
  obtain ⟨w366876, rfl, x1, -⟩ := q.lift w454046 ν₂
  obtain ⟨θ, v, v1, v2, v3, w490815, -, w269817, v6, w623771⟩ := t.w456816 r w557745 w076561 hT nm (w366876 := w366876) (fun a σ u => by
    have x0 := (w454046.v580090 a₀ w366876).trans w595371.1
    rcases w850106 σ with ⟨o, z, w838305, w862646⟩ | w838305
    · obtain rfl := d.w344792 u (d.w535553 w862646) f₀
      exact w838305.elim (fun w838305 => w838305 ▸ x0) fun w838305 => by rw [v011509.w964868 w838305, x0, neg_zero]
    by_cases! o : ∃ j, (w364621 e F * e.P₀) j a ≠ 0
    · obtain ⟨j, o⟩ := o
      refine (w454046.v580090 o w366876).trans (w595371.2 j (funext fun b => w316243 e.toLoc ((w855738 j b).trans ((congrFun (w716309 _ ?_) b).trans (map_zero _).symm))))
      rintro _ ⟨z, w862646, rfl⟩
      have := fr.lm (S σ (e.P₀ *ᵥ w779527 k)) z
      rw [w838305 z w862646, mulVec_zero, d.w801719 u f₀, mulVec_smul, mulVec_mulVec, q.v345744 o (q.w312908 o ((d.sj σ).w312908 u f₀)), smul_smul, map_smul,
        LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero u o)
    · exact x1 a (funext fun j => by simpa using o j)) w582664
  refine ⟨θ, _, w317680 (u := fun k => v157470 v (V k)) fun k => w184731 v3 _, v1, ?_, fun a a' => ?_, w865829 ?_, v6, w623771⟩
  · rw [← Matrix.mul_one (_ * v083616 θ), ← d.r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (v083616 θ), v2, ← Matrix.mul_assoc, w514042, w014189, Matrix.mul_assoc,
      Matrix.mul_assoc, d.r, Matrix.mul_one]
  · rw [w150603, w555103.w857491, diagonal_sub, diagonal_apply, pow_one, Ideal.mem_span_singleton]
    split_ifs
    exacts [by rw [w886156, dotProduct_mulVec]; exact w490815 _, dvd_zero _]
  · have w838305 : v083616 θ = e.P₀ * w364621 e (w150603 e.H₀ v) * e.P₀⁻¹ := by rw [← v2, mul_assoc, d.r, mul_one]
    have w862646 : Commute (w364621 e (w150603 e.H₀ v)) (w364621 e (w150603 e.H₀ u)) := by
      change _ * _ = _ * _
      rw [← w014189, ← w014189, v011509.w119666, v011509.w119666, mul_comm]
    have w023185 := (((w269817 g g1).mul_right w862646).mul_right (w269817 g' g2)).eq
    rw [w728465, w728465, t1, w838305]
    linear_combination (norm := noncomm_ring) e.P₀ * w023185 * e.P₀⁻¹            + e.P₀ * w364621 e (w150603 e.H₀ v) * d.w384715 * g * w364621 e (w150603 e.H₀ u) * g' * e.P₀⁻¹ -
      e.P₀ * g * w364621 e (w150603 e.H₀ u) * g' * d.w384715 * w364621 e (w150603 e.H₀ v) * e.P₀⁻¹
end w581521.w556393.w786757
