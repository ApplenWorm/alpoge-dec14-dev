import P.M56085
import P.M61982
import P.M52380

set_option autoImplicit false
noncomputable section
namespace w803620.w707098
open Submodule Set Filter
open w740347.w196953 (w196953 w033648 w727035 w452652 w398963 w878349 w199037 w139207 w023119)
open w740347.w821864 (w682062 w696482 v035323 w537204 w595857)
open w740347.w821864.w961996 (w538126 w364730)
open w740347.w821864.w314287 (w315637 w806458 w910035 w138166 w909459 w499298)
open w848704 (w687479)
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra w687479 Ω] [Algebra Ω R] [Algebra w687479 R] [Algebra Ω L] [Algebra w687479 L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I] {W : w696482 w687479} {ι : I → R →ₐ[Ω] L} [IsScalarTower w687479 Ω R] [IsScalarTower w687479 Ω L] [w682062 w687479 Ω] [w682062 w687479 R] [w682062 w687479 L]
theorem _root_.w803620.w190629.w986565 {μ : w236054 Ω R} (w715666 : w743359) (lim : w719631) (hW : v035323 W) {t : τ → Ω} {y : κ → R} {D₀ D₁ D₂} (f₀ : w387038 (k := w687479) t D₀) (f₁ : w387038 (k := w687479) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : w387038 (k := w687479) (Z t y ι) D₂) (un : ∀ D, w387038 (k := w687479) (Z t y ι) D → D = D₂) {V K : Submodule Ω R} {M 𝒦 : Submodule w687479 L} (w249025 : V.FG) (w413455 : K.FG) (w524152 : M.FG)
    (w134711 : 𝒦.FG) {m N i c c' l : ℕ} {b : Fin l → Ω} (hb : range t ⊆ range b)
    (w884758 : w820043 W t y (m + 2) N fun p _ C J => ∀ g ∈ w199037 (W Ω p) (W R p) V ^ (J - i) * w199037 _ _ K, C g ∈ w199037 (W Ω p) (W R p) V) (w807320 : span Ω (𝒦 : Set L) = pm ι K)
    (w510597 : ∀ g ∈ 𝒦, w122644 w687479 μ t y ι ((m + 2) * (N + i)) c' b g) (hM : ∀ g ∈ M, w122644 w687479 μ t y ι (m + 2) c b g ∧ g ∈ pm ι V) : ∃ M' : Submodule w687479 L, M'.FG ∧
      (∀ g ∈ M', w122644 w687479 μ t y ι (m + 2) (max (c - 1) ((Fintype.card τ + 1) * (m + 2))) b g ∧ g ∈ pm ι V) ∧
      w820043 W t y (m + 2) N fun p _ C J => ∀ F ≤ w199037 (W Ω p) (W R p) V, ∀ F' ≤ w199037 (W Ω p) (W R p) V, w446596 p (w398963 _ ∘ y) C (F ^ (J - i) * w199037 _ _ K) F' →
        w591806 W ι p (v379560 W V p F) M → w591806 W ι p (v379560 W V p F') M' := by
  obtain ⟨B, hB⟩ : ∃ B, B = span w687479 (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  have w953869 : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have w983981 := v233583 hW t w524152 w134711 hB m (Fintype.card τ) N i
  have cr := w133764 w715666 hW f₀ f₁ f₂
  obtain ⟨M', w502598, w603786, w544947, val⟩ := lim W hW L _ (Z t y ι) (m + 2) (1 + (m + 2) * (N + i)) _ _ (Nat.succ_pos _) ((w524152.pow (m + 1)).mul (w953869.pow (Fintype.card τ * (m + 2))))
    (((w524152.pow (1 + (N + i) * m)).mul w134711).mul (w953869.pow (Fintype.card τ * (m + 2) * (N + i)))) D₂ f₂
  unfold w820043 at w884758 ⊢
  have w013148 := w544947 Ω (pm ι V) (w909459 Finset.univ fun i => w249025.map (ι i).toLinearMap) (by
    unfold w740347.w821864.w767388
    filter_upwards [w123296 Ω R L hW, hom ι hW, cr, w983981, w884758, w294552 ι hW w249025, w294552 ι hW w413455, w139160 Ω hW w134711] with p o hm cr w983981 w884758 bV w892533 w279451 _ C' hC' j r hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    obtain rfl := Finset.mem_singleton.1 hr
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := w731930 (W w687479 p) (W Ω p) (W L p)
    have w513829 : (m + 1) * j + (1 + (N + i) * m) + i + N = (m + 1) * (j + (N + i)) + 1 := by ring
    have a := (sec ι' h C C' hC hC' _ _ (w884758 C (j + (N + i)) _ hC (hp.trans (by ring)) w513829)).1 g (v537254 ι' (w398963 _ ∘ t) (M := w199037 (W w687479 p) (W L p) M)
      ((span_le.2 fun a x => by
        obtain ⟨g, a1, a2, a3⟩ := w538126.1 x
        exact w538126.2 ⟨g, (hM g a1).2, a2, a3⟩).trans (bV ι' h).le) (Eq.trans w279451 (by rw [w807320]; exact w892533 ι' h)) ((w983981 j _ hp w513829).le hg))
    obtain ⟨g', a1, -, a2⟩ := w538126.1 ((bV ι' h).ge a)
    exact ⟨g', a1, a2⟩)
  refine ⟨M', w502598, fun g hg => ⟨fun D w900527 O w726233 π hπ => ?_, w013148 hg⟩, ?_⟩
  · rw [un D w900527]
    obtain ⟨β, -, w564077, hβ⟩ := w549013 (algebraMap Ω L ∘ b) O
    have h1 := w017923 (algebraMap Ω L ∘ b) O
    have w243174 : M ≤ w404386 D₂ (m + 2) (ht (algebraMap Ω L ∘ b) O ^ c * O.valuation π⁻¹ ^ (m + 2 - (m + 2) ⌈/⌉ μ I L ι O)) w687479 w726233.2 := fun g x =>
      (w803620.w190629.v798554 hπ.1).1 ((hM g x).1 D₂ f₂ O w726233 π hπ)
    have w752815 : 𝒦 ≤ w404386 D₂ ((m + 2) * (N + i)) (ht (algebraMap Ω L ∘ b) O ^ c' * O.valuation π⁻¹ ^ ((m + 2) * (N + i) - ((m + 2) * (N + i)) ⌈/⌉ μ I L ι O)) w687479 w726233.2 := fun g x =>
      (w803620.w190629.v798554 hπ.1).1 (w510597 g x D₂ f₂ O w726233 π hπ)
    have w158012 : B ≤ w404386 D₂ 0 (ht (algebraMap Ω L ∘ b) O) w687479 w726233.2 := hB.le.trans (span_le.2 (by
      rintro _ (rfl | ⟨a, rfl⟩)
      · exact w622566.2 ((map_one _).trans_le h1)
      · obtain ⟨x, e⟩ := hb ⟨a, rfl⟩
        have := w647261 (algebraMap Ω L ∘ b) O x
        rw [Function.comp_apply, e] at this
        exact w622566.2 this))
    have aG := w610450 (w601208 w243174 (m + 1)) (w601208 w158012 (Fintype.card τ * (m + 2)))
    have aH := w610450 (w610450 (w601208 w243174 (1 + (N + i) * m)) w752815) (w601208 w158012 (Fintype.card τ * (m + 2) * (N + i)))
    have nm := v952775 (c := c) (q := Fintype.card τ) (m := m) (c' := max (c - 1) ((Fintype.card τ + 1) * (m + 2))) (Nat.le_add_of_sub_le (le_max_left _ _)) (le_max_right _ _)
    refine (w803620.w190629.v798554 hπ.1).2 ?_
    show w588642 D₂ O (m + 2) g (ht (algebraMap Ω L ∘ b) O ^ max (c - 1) ((Fintype.card τ + 1) * (m + 2)) * O.valuation π⁻¹ ^ (m + 2 - (m + 2) ⌈/⌉ μ I L ι O))
    have w001209 := w803620.w190629.flat m (μ I L ι O) ((m + 2) * (N + i))
    have u1 : 1 < O.valuation π⁻¹ := by rw [map_inv₀]; exact (one_lt_inv₀ (O.valuation.pos_iff.2 hπ.1)).2 hπ.2.1
    generalize max (c - 1) ((Fintype.card τ + 1) * (m + 2)) = e at nm ⊢
    generalize m + 2 - (m + 2) ⌈/⌉ μ I L ι O = f at aG aH w001209 ⊢
    generalize (m + 2) * (N + i) - ((m + 2) * (N + i)) ⌈/⌉ μ I L ι O = f' at aH w001209
    generalize ht (algebraMap Ω L ∘ b) O = h at aG aH h1 hβ ⊢
    have w573381 : O.valuation (β ^ e * π⁻¹ ^ f) = h ^ e * O.valuation π⁻¹ ^ f := by rw [map_mul, map_pow, map_pow, hβ]
    refine v508012 (val O w726233 (m + 1) (β ^ e * π⁻¹ ^ f) (mul_ne_zero (pow_ne_zero _ w564077) (pow_ne_zero _ (inv_ne_zero hπ.1))) ?_ g hg) rfl w573381.le
    rw [w573381]
    by_cases z : h = 1 ∧ f = 0
    · obtain rfl := w001209 z.2
      obtain ⟨rfl, rfl⟩ := z
      exact .inr ⟨fun g x => v508012 (aG x) (by ring) (by simp), fun g x => v508012 (aH x) (by ring) (by simp)⟩
    · exact .inl ⟨_, w803620.w190629.w938749 h1 u1 nm z, fun g x => v508012 (aG x) (by ring) le_rfl⟩
  · unfold w740347.w821864.w767388 at w603786
    filter_upwards [w123296 Ω R L hW, hom ι hW, cr, w983981, w294552 ι hW w413455, w139160 Ω hW w134711, w603786, (eventually_ge_atTop (1 + (m + 2) * (N + i))).filter_mono (inf_le_left : w727035 ≤ atTop)]
      with p o hm cr w983981 w892533 w279451 w656176 ge _ C j J hC hp w513829 F lF F' w806160 on sp _ T hT
    obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show N + i ≤ j from Nat.le_of_mul_le_mul_left (show (m + 2) * (N + i) ≤ (m + 2) * j by omega) (Nat.succ_pos _))
    obtain ⟨ι', h, h'⟩ := hm
    obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
    have := w731930 (W w687479 p) (W Ω p) (W L p)
    obtain rfl : T = pm ι' F' := hT.trans (w859727 h h' w806160)
    have hp' : p = (m + 2) * j + (1 + (m + 2) * (N + i)) := hp.trans (by ring)
    obtain ⟨M₀, l₀, e₀⟩ : ∃ M₀ ≤ w199037 (W w687479 p) (W L p) M, span (w452652 (W Ω p)) (M₀ : Set (w452652 (W L p))) = pm ι' F :=
      ⟨(pm ι' F).restrictScalars _ ⊓ w199037 _ _ M, inf_le_right, le_antisymm (span_le.2 fun _ a => a.1)
        ((sp (pm ι' F) (w859727 h h' lF).symm).trans (span_mono fun a x => ⟨x.1, subset_span x.2⟩))⟩
    have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (M₀ ^ (J - i) * w199037 _ _ 𝒦) on.2 (by rw [w538789, e₀, w279451, w807320, w892533 ι' h, w898319])
    refine e1.ge.trans (span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), w656176 C' hC' j _ (Finset.mem_singleton_self _) hp' g
      ((w983981 j J hp' w513829).ge (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' l₀ _) le_rfl) hg))⟩
end
theorem _root_.w803620.w190629.w988386 (w676138 : w803620.w846000) (pow : w803620.w896348) (w715666 : w803620.w743359) (lim : w803620.w719631) : w803620.w463188 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ w442252 tb w357546 w281695 _ W hW I _ _ L _ _ _ _ ι w857491 V M w249025 w524152
  have := w684624 w687479 Ω
  obtain ⟨fL, -, -, w768640, -⟩ := pow.2 Ω R w357546.fg w281695 L I ι w857491
  have w971688 := v021549.trans w442252 w357546.fg
  replace fL := v021549.trans w442252 fL
  have := w510753 w442252
  have := w510753 w971688
  have := w510753 fL
  obtain ⟨⟨D₀, f₀, -⟩, -⟩ := w676138 w687479 Ω w442252 τ t tb
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := w676138 w687479 R w971688 _ _ (w398686 tb w357546.tb)
  obtain ⟨⟨D₂, f₂, un⟩, -⟩ := w676138 w687479 L fL _ (Z t y ι) (w398686 tb (w768640 κ y w357546.tb))
  refine ⟨fun E lE w717726 => ?_, fun m hm N ρ c l b K 𝒦 hb w884758 hK hM => ?_⟩
  · obtain ⟨s, rfl⟩ := w524152
    rw [span_span_of_tower] at w717726
    filter_upwards [hom ι hW, w294552 ι hW (w249025.of_le lE), (w537204 W hW Ω L).2.2.1 s s.finite_toSet] with p hm w208379 bs _ _ T hT
    obtain ⟨ι', h, h'⟩ := hm
    obtain rfl : T = span _ (w398963 (W L p) '' s) := hT.trans ((w859727 h h' (show w199037 _ _ E ≤ w199037 _ _ V from span_mono (image_mono lE))).trans
      ((w208379 ι' h).symm.trans ((congrArg _ w717726.symm).trans bs.1)))
    exact span_mono fun a x => ⟨subset_span x, image_mono subset_span x⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m from hm)
    have le := fun i : Fin (ρ + 1) => Nat.lt_succ_iff.1 i.2
    choose c' hc using fun i : Fin (ρ + 1) => (hK i (le i)).2.2.2
    unfold w366016 w820043 at w884758
    choose M' a1 a2 a3 using fun i : Fin (ρ + 1) => w803620.w190629.w986565 w715666 lim hW f₀ f₁ f₂ un w249025 (hK i (le i)).1 w524152 (hK i (le i)).2.1 (m := m) (N := N) (i := i) hb
      (by
        unfold w820043
        filter_upwards [w884758] with p h _ C j J x y z using h C j J x y z i (le i)) (hK i (le i)).2.2.1 (hc i) hM
    refine ⟨⨆ i, M' i, fg_iSup _ a1, fun g hg => ?_, ?_⟩
    · refine iSup_induction M' (motive := fun g => w122644 w687479 μ t y ι (m + 2) (max (c - 1) ((Fintype.card τ + 1) * (m + 2))) b g ∧ g ∈ pm ι V) hg a2
        ⟨fun D _ O w726233 π _ => ?_, zero_mem _⟩ fun x x' p q => ⟨fun D f O w726233 π u => ?_, add_mem p.2 q.2⟩
      · rw [zero_mul]
        exact (w404386 D _ _ w687479 w726233.2).zero_mem
      · rw [add_mul]
        exact (p.1 D f O w726233 π u).add (q.1 D f O w726233 π u)
    · unfold w820043 at a3 ⊢
      filter_upwards [eventually_all.2 a3] with p h _ C j J x y z i hi F lF F' w806160 on sp _ T hT
      exact (h ⟨i, Nat.lt_succ_of_le hi⟩ C j J x y z F lF F' w806160 on sp T hT).trans (span_mono fun a u => ⟨u.1, u.2.imp fun _ v => ⟨mem_iSup_of_mem _ v.1, v.2⟩⟩)
end w803620.w707098
