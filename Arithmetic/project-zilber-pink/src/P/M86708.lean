import P.M43640
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
namespace w581521.w608183
open Matrix
open L (w954675)
section w551107
variable {Γ : Type} [Group Γ]
end w551107
section w609556
open Matrix
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
end w609556
section w967946
open Matrix
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
end w967946
section w151987
open Matrix
theorem w688258 [w399838.T.Sc] (w446521 : w581521.w608183.T.w681509) (c : ℕ) : w399838.T.w213904 (w399838.T.w943200 c) (w399838.T.v836415 1) w399838.T.w943200 fun w661683 : ℕ => ∀ (n : ℕ) (L : w148367 n) (l : ℕ) [Fact l.Prime] (a β : ℕ) (B : Prop)
    (δ w t : w872068 n l) (d : w449706 L l c a β B δ w t), B → w488775 (w972854 l) ((l : ℝ) ^ (2 * a + w661683 * β)) t := by
  obtain ⟨w661683, hG⟩ := w446521 c
  refine ⟨w661683, fun n L l _ a β B δ w t d hB => ?_⟩
  have w308160 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have w239942 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hlq : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have w009678 : 2 ≤ c := by have := d.ok.1.1; omega
  have w471626 := hG n L ℚ_[l] (w972854 l) ((l : ℝ) ^ β) d.ok.1
  have hx2 : w873665 L 2 d.x := d.ty.1.w084346.2.1
  have hxc : w873665 L c d.x := by
    have h2 : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L d.x i) = ⊤ := hx2
    show (⨆ i ∈ Set.Icc (-(c : ℤ)) (c : ℤ), wt L d.x i) = ⊤
    refine eq_top_iff.2 (h2.symm.le.trans (biSup_mono fun i hi => ?_))
    simp only [Set.mem_Icc] at hi ⊢
    push_cast at hi
    omega
  have hxb : v080436 (w972854 l) ((l : ℝ) ^ β) d.x := d.w236842.1 d.x (by simp)
  choose π _ w429795 hπ using fun i : ℤ => w471626 d.x hxc hxb {i}
  have hB0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ w661683 := by positivity
  have w221876 : (0 : ℝ) ≤ (l : ℝ) ^ (2 * a) := by positivity
  have e2 : ((l : ℝ) ^ (2 * a + w661683 * β)) = (l : ℝ) ^ (2 * a) * ((l : ℝ) ^ β) ^ w661683 := by
    rw [← pow_mul, ← pow_add, mul_comm β w661683]
  rw [d.tt.2.1 hB, e2]
  refine ⟨w110689 L d.x hx2 d.t₀.1 (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) d.tt.2.2 π hπ _ _ ?_ w429795 w221876 hB0,
    w110689 L d.x hx2 (d.t₀⁻¹).1 (fun i => ((l : ℚ_[l]) ^ ((a : ℤ) * i))⁻¹) ?_ π hπ _ _ ?_ w429795 w221876 hB0⟩
  · intro i h1 _
    rw [Padic.norm_p_zpow, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ w239942 (by push_cast; nlinarith)
  · intro i y hy
    exact w323030 (zpow_ne_zero _ hlq) (d.tt.2.2 i y hy)
  · intro i _ h2
    rw [norm_inv, Padic.norm_p_zpow, ← _root_.zpow_neg, neg_neg, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ w239942 (by push_cast; nlinarith)
end w151987
section w147564
open Matrix
end w147564
section w315976
variable {Γ : Type} [Group Γ]
end w315976
section w105872
variable {Γ : Type} [Group Γ]
end w105872
section w852901
open Matrix
variable {n : ℕ} {l : ℕ} [Fact l.Prime]
end w852901
section w937056
open Matrix
theorem w983750 [w399838.T.Sc] (w914964 : w581521.w608183.T.w024916) (w504600 : w581521.w608183.T.w700140) (w612500 : w581521.w608183.T.w851379) (w565575 : w581521.w608183.T.w296086) (w048529 : w330313) (w797025 : w618805)
    (w277366 : w581521.w608183.T.w643235) (w446521 : w581521.w608183.T.w681509) : w581521.w608183.T.w641812 := by
  intro c
  obtain ⟨w359147, hD⟩ := w914964 c
  obtain ⟨w825489, hT⟩ := w504600 c
  obtain ⟨w296332, hM⟩ := w612500 c
  obtain ⟨w176785, hS⟩ := w565575 c
  obtain ⟨w110973, hE⟩ := w277366 c
  obtain ⟨w661683, hG⟩ := w688258 w446521 c
  refine ⟨max (max w359147 w825489) (max (max w296332 w176785) 1), fun C hC => ?_⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨hCD, w364377⟩, ⟨w624850, hCS⟩, w821773⟩ := hC
  obtain ⟨CD', hD'⟩ := hD C hCD
  obtain ⟨w672928, hT'⟩ := hT C w364377
  obtain ⟨w941427, hM'⟩ := hM C w624850
  obtain ⟨w997517, hS'⟩ := hS C hCS
  refine ⟨w661683 + w997517 + (2 * w997517 + 1) * c ^ 2 + C * c ^ 2 + (2 * w941427 + 1) * c ^ 2, ?_⟩
  intro n L l _ a β B δ w t d hB
  classical
  have w159769 : l.Prime := Fact.out
  have w377836 : 0 < l := w159769.pos
  have w239942 : (1 : ℝ) ≤ l := by exact_mod_cast w159769.one_lt.le
  have hβ := w014765 L d.ok.1
  have hnc : n ≤ c := by have := d.ok.1.1; omega
  have hn2 : n ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hnc 2
  set w682326 := w513889 L l ⊓ v888293 {δ.1, w.1} with w835499
  set w381933 := G L ℚ_[l] ⊓ v888293 {δ.1, w.1} with w496436
  have w400802 : t ∈ w381933 := d.tt.1
  have w449538 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 w400802).1
  obtain ⟨w770321, s, w862527, hst⟩ := hT' n L l a β B δ w t d hB
  have w238992 := (hE n L ℚ_[l] (w972854 l) ((l : ℝ) ^ β) d.ok.1).2.1
  have w802162 := hG n L l a β B δ w t d hB
  have w396134 : w682326 ≤ w381933 := fun g hg =>
    Subgroup.mem_inf.2 ⟨(w220316 L (Subgroup.mem_inf.1 hg).1).1, (Subgroup.mem_inf.1 hg).2⟩
  have w864821 : w682326 ≤ w513889 L l := inf_le_left
  have w081928 : ∀ g ∈ w513889 L l, g ∈ w381933 → g ∈ w682326 := fun g h1 h2 => Subgroup.mem_inf.2 ⟨h1, (Subgroup.mem_inf.1 h2).2⟩
  have w246266 := w567348 d C w821773
  have w303822 : d.P C ≤ w513889 L l := w246266.trans inf_le_left
  have hPG : ∀ k ∈ d.P C, k ∈ G L ℚ_[l] := fun k hk => (w220316 L (w303822 hk)).1
  have hPe : ∀ k ∈ d.P C, k ∈ v888293 {d.e} := fun k hk => by
    obtain ⟨h1, _⟩ := Subgroup.mem_inf.1 hk
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨_, h5⟩ := Subgroup.mem_inf.1 h3
    exact w432574 (by simp) h5
  have w920129 : ∀ x y z : w872068 n l, x ∈ G L ℚ_[l] → y ∈ G L ℚ_[l] → z ∈ G L ℚ_[l] → x * y * z ∈ G L ℚ_[l] :=
    fun x y z hx hy hz => (G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem hx hy) hz
  have hcomm : ∀ z ∈ w381933, w682326.relIndex (w682326.map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z hz
    obtain ⟨N, hN⟩ := w269135 z
    obtain ⟨s', _, hs'⟩ := w948159 w797025 L (2 * N) β hβ
    refine (w601358 w682326 (w513889 L l) _ s' ?_ ?_).1
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
      obtain ⟨w009056, w674330, w399631⟩ := w220316 L (w864821 hk)
      have w382856 : z ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hz).1
      have e : (MulAut.conj z).toMonoidHom k = z * k * z⁻¹ := by simp [MulAut.conj_apply]
      rw [e]
      exact hs' _ (w920129 _ _ _ w382856 w009056 ((G L ℚ_[l]).inv_mem w382856)) (w909464 hN w674330 w399631)
    · intro g hg g' hg' h3
      have hle := w628935 w381933 w682326 w396134 hz
      exact w081928 _ h3 (w381933.mul_mem (w381933.inv_mem (hle hg)) (hle hg'))
  have w036682 := w079784 d hB C w821773
  obtain ⟨sY, _, hsY⟩ := w948159 w797025 L (2 * (2 * a + w661683 * β)) β hβ
  have w348551 : {y : w872068 n l ⧸ d.K' | ∃ k ∈ d.P C, ((k * t : w872068 n l) : w872068 n l ⧸ d.K') = y}.Finite := by
    refine (w454516 _ sY (fun a' => if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ w513889 L l then
      ((h.choose * t : w872068 n l) : w872068 n l ⧸ d.K') else ((1 : w872068 n l) : w872068 n l ⧸ d.K')) ?_).1
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨w009056, w674330, w399631⟩ := w220316 L (w303822 hk)
    have hb : w488775 (w972854 l) ((l : ℝ) ^ (2 * (2 * a + w661683 * β))) (t⁻¹ * k * t) := by
      have := w909464 (w295203 w802162) w674330 w399631
      rwa [inv_inv] at this
    obtain ⟨a', ha', h3⟩ := hsY _ (w920129 _ _ _ ((G L ℚ_[l]).inv_mem w449538) w009056 w449538) hb
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ w513889 L l := ⟨k, hk, h3⟩
    refine ⟨a', ha', ?_⟩
    simp only [dif_pos hex]
    obtain ⟨w532320, w687945⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine w036682 _ ((d.P C).mul_mem ((d.P C).inv_mem w532320) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * hex.choose * t))⁻¹ * (a'⁻¹ * (t⁻¹ * k * t)) := by group
    rw [e2]
    exact (w513889 L l).mul_mem ((w513889 L l).inv_mem w687945) h3
  obtain ⟨s0, w167714, hs0⟩ := w797025 n L l 0 (C * β)
  let w816711 : w872068 n l → w872068 n l := fun a' =>
    if h : ∃ m ∈ w682326, a'⁻¹ * m ∈ w943703 L (w972854 l) ((l : ℝ) ^ (C * β))⁻¹ then h.choose else 1
  let w886459 := (s0.filter (fun a' => ∃ m ∈ w682326, a'⁻¹ * m ∈ w943703 L (w972854 l) ((l : ℝ) ^ (C * β))⁻¹)).image w816711
  have w300637 : w886459.card ≤ l ^ ((2 * 0 + C * β) * n ^ 2) :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans w167714
  have w122819 : ∀ a' ∈ w886459, a' ∈ w682326 := by
    intro a' ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha'
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [w816711, dif_pos hb']
    exact hb'.choose_spec.1
  have w227108 : ∀ m ∈ w682326, ∃ a' ∈ w886459, a'⁻¹ * m ∈ d.P C := by
    intro m hm
    obtain ⟨w763151, w674330, w399631⟩ := w220316 L (w864821 hm)
    obtain ⟨b, hb, w367314⟩ := hs0 m w763151 ⟨by simpa using w674330, by simpa using w399631⟩
    have hex : ∃ m ∈ w682326, b⁻¹ * m ∈ w943703 L (w972854 l) ((l : ℝ) ^ (C * β))⁻¹ := ⟨m, hm, w367314⟩
    refine ⟨w816711 b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hex⟩, rfl⟩, ?_⟩
    simp only [w816711, dif_pos hex]
    obtain ⟨hm0, w259467⟩ := hex.choose_spec
    have hmem : hex.choose⁻¹ * m ∈ w682326 := w682326.mul_mem (w682326.inv_mem hm0) hm
    have w370123 : hex.choose⁻¹ * m ∈ w943703 L (w972854 l) ((l : ℝ) ^ (C * β))⁻¹ := by
      have e : hex.choose⁻¹ * m = (b⁻¹ * hex.choose)⁻¹ * (b⁻¹ * m) := by group
      rw [e]
      exact (w943703 L (w972854 l) _).mul_mem ((w943703 L (w972854 l) _).inv_mem w259467) w367314
    exact w740296 d hB C _ (w864821 hmem) (Subgroup.mem_inf.1 hmem).2 w370123
  have hN1 : ∀ k' ∈ d.P C, ∃ T : Finset (w872068 n l ⧸ d.K'), T.card ≤ l ^ ((2 * (w941427 * β) + β) * n ^ 2) ∧
      ∀ k ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ w513889 L l) →
        ((k * t : w872068 n l) : w872068 n l ⧸ d.K') ∈ T := by
    intro k' hk'
    obtain ⟨s1, w796010, hs1⟩ := w948159 w797025 L (w941427 * β) β hβ
    let F : w872068 n l → w872068 n l ⧸ d.K' := fun a' =>
      if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ w513889 L l then
        ((h.choose * t : w872068 n l) : w872068 n l ⧸ d.K') else ((1 : w872068 n l) : w872068 n l ⧸ d.K')
    refine ⟨s1.image F, Finset.card_image_le.trans w796010, ?_⟩
    rintro k hk ⟨g, hg, w112245, h3⟩
    have hq : k'⁻¹ * k ∈ d.P C := (d.P C).mul_mem ((d.P C).inv_mem hk') hk
    have w536161 := hPG k' hk'
    have hg' : k'⁻¹ * g * k' ∈ G L ℚ_[l] := w920129 _ _ _ ((G L ℚ_[l]).inv_mem w536161) hg w536161
    have w718143 : (k'⁻¹ * g * k').1 * d.e = d.e := by
      obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 (hPe k' hk')
      rw [Submonoid.mem_centralizer_iff] at c1 c2
      have e1 := c1 d.e (Set.mem_singleton _)
      have e2 := c2 d.e (Set.mem_singleton _)
      rw [Units.val_mul, Units.val_mul, mul_assoc, ← e1, ← mul_assoc, mul_assoc ((k'⁻¹ : w872068 n l) : w427199 n ℚ_[l]), w112245,
        ← e2, mul_assoc, Units.inv_mul, mul_one]
    have w977972 : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t ∈ w513889 L l := by
      have e : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t = (k' * t)⁻¹ * g * (k * t) := by group
      rw [e]
      exact h3
    have w700477 := hM' n L l a β B δ w t d hB (k'⁻¹ * k) hq _ hg' w718143 w977972
    have w139292 : t⁻¹ * (k'⁻¹ * k) * t ∈ G L ℚ_[l] := w920129 _ _ _ ((G L ℚ_[l]).inv_mem w449538) (hPG _ hq) w449538
    obtain ⟨a', ha', h4⟩ := hs1 _ w139292 w700477
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ w513889 L l := ⟨k, hk, h4⟩
    refine Finset.mem_image.2 ⟨a', ha', ?_⟩
    simp only [F, dif_pos hex]
    obtain ⟨w532320, w560937⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine w036682 _ ((d.P C).mul_mem ((d.P C).inv_mem w532320) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * (k'⁻¹ * hex.choose) * t))⁻¹ * (a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t)) := by group
    rw [e2]
    exact (w513889 L l).mul_mem ((w513889 L l).inv_mem w560937) h4
  have w633752 : ∀ u, w265173 L (w972854 l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u →
      l ^ a ≤ l ^ (w997517 * β) * (w513889 L l).relIndex (w381933 ⊓ MulAction.stabilizer (w872068 n l) ((u * t : w872068 n l) : w872068 n l ⧸ d.K')) ∧
      (w682326.map (MulAut.conj t).toMonoidHom).relIndex
        (w381933 ⊓ MulAction.stabilizer (w872068 n l) ((u * t : w872068 n l) : w872068 n l ⧸ d.K')) ≤ l ^ ((2 * (w997517 * β) + β) * n ^ 2) := by
    intro u hu
    obtain ⟨w084595, w783067⟩ := hS' n L l a β B δ w t d hB u hu
    refine ⟨w084595, ?_⟩
    obtain ⟨s2, w759313, w344415⟩ := w948159 w797025 L (w997517 * β) β hβ
    refine ((w601358 (w682326.map (MulAut.conj t).toMonoidHom) ((w513889 L l).map (MulAut.conj t).toMonoidHom)
      (w381933 ⊓ MulAction.stabilizer (w872068 n l) ((u * t : w872068 n l) : w872068 n l ⧸ d.K')) (s2.image fun a' => t * a' * t⁻¹)
      ?_ ?_).2).trans (Finset.card_image_le.trans w759313)
    · intro g hg
      have w455624 : g ∈ w381933 := (Subgroup.mem_inf.1 hg).1
      have w839725 : g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 w455624).1
      obtain ⟨a', ha', h4⟩ := w344415 _ (w920129 _ _ _ ((G L ℚ_[l]).inv_mem w449538) w839725 w449538) (w783067 g hg)
      refine ⟨t * a' * t⁻¹, Finset.mem_image.2 ⟨a', ha', rfl⟩, Subgroup.mem_map.2 ⟨a'⁻¹ * (t⁻¹ * g * t), h4, ?_⟩⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · intro g hg g' hg' h3
      obtain ⟨k, hk, w105152⟩ := Subgroup.mem_map.1 h3
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at w105152
      have hk' : k = t⁻¹ * (g⁻¹ * g') * t := by rw [← w105152]; group
      have w759933 : k ∈ w381933 := by
        rw [hk']
        exact w381933.mul_mem (w381933.mul_mem (w381933.inv_mem w400802)
          (w381933.mul_mem (w381933.inv_mem (Subgroup.mem_inf.1 hg).1) (Subgroup.mem_inf.1 hg').1)) w400802
      refine Subgroup.mem_map.2 ⟨k, w081928 k hk w759933, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact w105152
  have w217862 : ∀ k ∈ d.P C, ∃ g ∈ w896646 L ℚ_[l], t⁻¹ * g * k * t ∈ d.K' := by
    intro k hk
    refine ⟨t * (k * t⁻¹ * k⁻¹), (w896646 L ℚ_[l]).mul_mem w770321
      (w406940 L w238992 k (w443620 L (hPG k hk)) _ ((w896646 L ℚ_[l]).inv_mem w770321)), ?_⟩
    have e : t⁻¹ * (t * (k * t⁻¹ * k⁻¹)) * k * t = k := by group
    rw [e]
    exact w246266 hk
  have hrefl : ∀ k ∈ d.P C, ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k * t) ∈ w513889 L l :=
    fun k _ => ⟨1, (G L ℚ_[l]).one_mem, by simp, by simp⟩
  have hsymm : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ w513889 L l) →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k' * t) ∈ w513889 L l := by
    rintro k _ k' _ ⟨g, hg, w112245, h3⟩
    refine ⟨g⁻¹, (G L ℚ_[l]).inv_mem hg, ?_, ?_⟩
    · calc (g⁻¹).1 * d.e = (g⁻¹).1 * (g.1 * d.e) := by rw [w112245]
        _ = d.e := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · have e : (k * t)⁻¹ * g⁻¹ * (k' * t) = ((k' * t)⁻¹ * g * (k * t))⁻¹ := by group
      rw [e]
      exact (w513889 L l).inv_mem h3
  have hsep : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, ((k * t : w872068 n l) : w872068 n l ⧸ d.K') = ((k' * t : w872068 n l) : w872068 n l ⧸ d.K') →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ w513889 L l := by
    intro k _ k' _ h
    refine ⟨1, (G L ℚ_[l]).one_mem, by simp, ?_⟩
    rw [mul_one]
    exact (Subgroup.mem_inf.1 (QuotientGroup.eq.1 h.symm)).1
  obtain ⟨V, S, hV1, hV2, w962639, w810971⟩ := w838676 d.K' (w513889 L l) w381933 w682326 (d.P C) (w896646 L ℚ_[l]) t
    (fun u => w265173 L (w972854 l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u)
    (fun k k' => ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ w513889 L l)
    (l ^ a) (l ^ (w997517 * β)) (l ^ ((2 * (w997517 * β) + β) * n ^ 2)) (l ^ ((2 * 0 + C * β) * n ^ 2))
    (l ^ ((2 * (w941427 * β) + β) * n ^ 2))
    (pow_pos w377836 a) inf_le_left w246266 w400802 w864821 w396134 w081928
    (hD' n L l a β B δ w t d)
    (fun u hu => w287066 L (w972854 l) hu)
    (fun m hm g hg => w406940 L w238992 m (w443620 L (w220316 L (w864821 hm)).1) g hg)
    w633752
    (fun S' w359282 h1 h2 => w916895 w048529 w381933 w682326 S' t s w400802 w862527 hst w396134 w359282 hcomm h1 h2)
    w348551.toFinset (fun y => w348551.mem_toFinset)
    w886459 w300637 w122819 w227108
    hrefl hsymm hsep hN1 w217862
  have w868705 : w661683 ≤ w661683 + w997517 + (2 * w997517 + 1) * c ^ 2 + C * c ^ 2 + (2 * w941427 + 1) * c ^ 2 := by
    simp only [add_assoc]; exact Nat.le_add_right _ _
  refine ⟨V.card, S.card, ⟨⟨inf_le_left, w303822, w402687 d _ (by omega), w449538,
    w470802 w802162 (pow_le_pow_right₀ w239942 (Nat.add_le_add_left (Nat.mul_le_mul w868705 le_rfl) _))⟩,
    ⟨V, le_rfl, hV1, hV2⟩,
    ⟨S, rfl, fun k hk => ⟨(w962639 k hk).1, (w962639 k hk).2.1,
      fun k' hk' g hg w112245 h3 => (w962639 k hk).2.2 k' hk' ⟨g, hg, w112245, h3⟩⟩⟩⟩, ?_⟩
  have h1 : (2 * (w997517 * β) + β) * n ^ 2 ≤ (2 * w997517 + 1) * c ^ 2 * β := by
    calc (2 * (w997517 * β) + β) * n ^ 2 = ((2 * w997517 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * w997517 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * w997517 + 1) * c ^ 2 * β := by ring
  have h2 : (2 * 0 + C * β) * n ^ 2 ≤ C * c ^ 2 * β := by
    calc (2 * 0 + C * β) * n ^ 2 = (C * β) * n ^ 2 := by ring
      _ ≤ (C * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = C * c ^ 2 * β := by ring
  have h3 : (2 * (w941427 * β) + β) * n ^ 2 ≤ (2 * w941427 + 1) * c ^ 2 * β := by
    calc (2 * (w941427 * β) + β) * n ^ 2 = ((2 * w941427 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * w941427 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * w941427 + 1) * c ^ 2 * β := by ring
  have w354342 : w997517 * β + (2 * (w997517 * β) + β) * n ^ 2 + (2 * 0 + C * β) * n ^ 2 + (2 * (w941427 * β) + β) * n ^ 2 ≤
      (w661683 + w997517 + (2 * w997517 + 1) * c ^ 2 + C * c ^ 2 + (2 * w941427 + 1) * c ^ 2) * β := by
    have e : (w661683 + w997517 + (2 * w997517 + 1) * c ^ 2 + C * c ^ 2 + (2 * w941427 + 1) * c ^ 2) * β =
        w661683 * β + (w997517 * β + (2 * w997517 + 1) * c ^ 2 * β + C * c ^ 2 * β + (2 * w941427 + 1) * c ^ 2 * β) := by ring
    rw [e]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h1) h2) h3
  have w462571 : l ^ (w997517 * β) * l ^ ((2 * (w997517 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
      l ^ ((2 * (w941427 * β) + β) * n ^ 2) ≤
      l ^ ((w661683 + w997517 + (2 * w997517 + 1) * c ^ 2 + C * c ^ 2 + (2 * w941427 + 1) * c ^ 2) * β) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right w377836 w354342
  calc V.card * l ^ a ≤ l ^ (w997517 * β) * l ^ ((2 * (w997517 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
        l ^ ((2 * (w941427 * β) + β) * n ^ 2) * S.card := w810971
    _ ≤ _ := Nat.mul_le_mul_right _ w462571
end w937056
end w581521.w608183
