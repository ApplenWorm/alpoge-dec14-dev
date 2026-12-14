import P.M16505
import P.M72277
import P.M42969
import P.M06413

section

noncomputable section

namespace w403962.w278415

open w357961.w560388.w846893 MvPolynomial w403962.w846893
open w357961.w080701 (w702044)
open w357961.w560388.w574028 (ex)

private theorem w114179 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [Field K] {ω : ι → ℝ} {a : v174850 dep} {γ : ℝ} (h : v957260 p ω a ≤ γ) :
    (monomial a (1 : K) : v129527 K dep) ∈ w271546 p dep K ω γ :=
  w606670.2 fun b hb => by rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem w449268 {p : ℕ} {ι : Type} {dep : ι → ℕ} {ω ω' : ι → ℝ} {a : v174850 dep}
    (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) : v957260 p ω a = v957260 p ω' a := by
  simp only [v957260, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v w573381 => by rw [h v w573381]

private def w608324 {r m : ℕ} (w : v973332 (w732678 r m)) :
    v973332 (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = w439130.v896959.v574918.w277002 then 1 else 0, w.1.2), w.2⟩

private theorem w519014 (p : ℕ) {r m : ℕ} (A : v174850 (w732678 r m)) :
    v957260 p 1 (A.mapDomain w608324) = v957260 p 1 A := by
  simp only [v957260, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
  rfl

private def w664854 (p r m : ℕ) : v174850 (w732678 r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1),
    Finsupp.single (w680416 (w439130.v896959.v574918.u v j)) ((ex r j - 1) * p ^ m)

private theorem w700717 (p : ℕ) [Fact p.Prime] (r m : ℕ) :
    w199037 p (w732678 r m) (w702044 p) (map (Int.castRingHom _) (w439130.v896959.w464261 r)) =
      monomial (w664854 p r m) 1 := by
  simp only [w664854, monomial_sum_one, ← X_pow_eq_monomial, w439130.v896959.w464261, map_prod, map_pow,
      map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [w199037, aeval_X, w317477, WittVector.coeff_mk, w732678, Nat.add_sub_cancel,
    Nat.zero_lt_succ, ↓reduceDIte]
  rw [← pow_mul, mul_comm]
  rfl

private theorem w429865 (p r m G : ℕ) {R : v174850 (w732678 r m)}
    (hR : ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ ex r j →
      (ex r j - 1) * G * p ^ m ≤ R (w680416 (w439130.v896959.v574918.u v j))) :
    G • w664854 p r m ≤ R := by
  intro w
  simp only [Finsupp.smul_apply, smul_eq_mul, w664854, Finsupp.finsetSum_apply]
  by_cases hw : ∃ v j, w680416 (w439130.v896959.v574918.u v j) = w
  · obtain ⟨v, j, rfl⟩ := hw
    have hinj : ∀ v' j', w680416 (m := m) (w439130.v896959.v574918.u v' j') = w680416
        (w439130.v896959.v574918.u v j) ↔
        v' = v ∧ j' = j := by
      refine fun v' j' => ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
      simpa [w680416] using congrArg (fun w : v973332 (w732678 r m) => w.1.1) h
    simp only [Finsupp.single_apply, hinj]
    rw [Fintype.sum_eq_single v fun v' w573381 => by simp [w573381],
      Fintype.sum_eq_single j fun j' hj => by simp [hj]]
    simp only [and_self, ↓reduceIte]
    rcases lt_or_ge (ex r j) 2 with he | he
    · simp [show ex r j - 1 = 0 by omega]
    · exact (le_of_eq (by ring)).trans (hR v j he)
  · simp only [not_exists] at hw
    simp [hw]

private theorem w657020 (p : ℕ) [Fact p.Prime] (r m : ℕ)
    (b : v174850 (w732678 r m))
    (hb : ∀ w ∈ b.support, w.1.1 ∉ ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002} : Finset
        (w439130.v896959.v574918 r))) :
    w185973 p (w702044 p) r m (monomial b 1) = monomial b 1 := by
  rw [aeval_unique (w185973 p (w702044 p) r m), aeval_monomial, monomial_eq, map_one, C_1,
    one_mul, one_mul]
  refine Finsupp.prod_congr fun w hw => ?_
  have hy := hb _ hw
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  exact congrArg (· ^ b w) (w426925 p r m w.1.1 w.1.2 w.2 hy.1 hy.2)

private theorem w068547 (p : ℕ) [Fact p.Prime] (r m : ℕ)
    (A : v174850 (w732678 r m))
    (hA : ∀ w ∈ A.support, w.1.1 ∈ ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002} : Finset
        (w439130.v896959.v574918 r))) :
    ev (w702044 p) (fun _ : Fin 7 => m + 1) (w601466 p (w702044 p) r m)
      (monomial (A.mapDomain w608324) 1) = w185973 p (w702044 p) r m (monomial A 1) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    fun _ _ _ => pow_add _ _ _, aeval_unique (w185973 p (w702044 p) r m), aeval_monomial, map_one,
    one_mul]
  refine Finsupp.prod_congr fun w hw => ?_
  obtain ⟨⟨y, j⟩, hj⟩ := w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA _ hw with rfl | rfl
  · exact congrArg (· ^ A _) (w303638 p r m j hj).symm
  · exact congrArg (· ^ A _) (w115172 p r m j hj).symm

private theorem w606862 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hk : w420626 r s l m ≤ k) (a : v174850 (w732678 r m))
    (h₁ : v957260 p 1 a ≤ ((r : ℝ) + 1 + 6 * r ^ 4) * ((2 * w439130.v896959.w355979 m * (l + s) : ℕ) : ℝ))
    (h₂ : v957260 p (w502878 {w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002}) a ≤ ((2 * w439130.v896959.w355979 m *
        (l + s) : ℕ) : ℝ))
    (ha : w227173 p r s l m a) :
    w185973 p (w702044 p) r m (monomial a 1) ∈
      (Submodule.span (w702044 p) {w426601 p _ r m w439130.v896959.v574918.v034202 ^ (w439130.v896959.w355979 m * (l
          - (2 * s + 1)))} ⊔
        w433691 p (w702044 p) r m k) *
          w271546 p (w732678 r m) _ 1 (w420626 r s l m) := by
  classical
  set D : ℝ := ((2 * w439130.v896959.w355979 m * (l + s) : ℕ) : ℝ) with hD
  set G := w439130.v896959.w355979 m * (l - (2 * s + 1))
  set A := a.filter
      fun w => w.1.1 ∈ ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002} : Finset (w439130.v896959.v574918 r))
  set R := a.filter
      fun w => w.1.1 ∉ ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002} : Finset (w439130.v896959.v574918 r))
  have hAs : ∀ w ∈ A.support, w.1.1 ∈ ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002} : Finset
      (w439130.v896959.v574918 r)) := fun w hw =>
    by_contra fun h => Finsupp.mem_support_iff.1 hw (Finsupp.filter_apply_neg _ _ h)
  have hRs : ∀ w ∈ R.support, w.1.1 ∉ ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002} : Finset
      (w439130.v896959.v574918 r)) := fun w hw h =>
    Finsupp.mem_support_iff.1 hw (Finsupp.filter_apply_neg _ _ (not_not.2 h))
  have w180920 : A + R = a := Finsupp.filter_add_filter_not a _
  have w313712 : ∀ y : w439130.v896959.v574918 r, (0 : ℝ) ≤ (1 : w439130.v896959.v574918 r → ℝ) y := fun _ => zero_le_one
  have hAa : v957260 p (w502878 {w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002}) a = v957260 p 1 A := by
    have w221876 : v957260 p (w502878 {w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002}) R = 0 := by
      rw [w449268 (ω' := 0) fun w hw => by simp [w502878, hRs w hw]]
      simp [v957260, Finsupp.weight_apply, Finsupp.sum]
    rw [← w180920, w763942, w221876, add_zero, w449268 (ω' := 1) fun w hw => by simp [w502878, hAs w hw]]
  have hAD : v957260 p 1 A ≤ D := hAa ▸ h₂
  have w795580 : v957260 p 1 A + v957260 p 1 R ≤ ((r : ℝ) + 1 + 6 * r ^ 4) * D := by rwa [← w763942, w180920]
  have w671926 := w073840 (p := p) w313712 A
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have w807921 : (r : ℝ) + 2 ≤ 6 * r ^ 4 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [pow_le_pow_left₀ zero_le_two this 3]
  have w352744 : (w420626 r s l m : ℝ) = 18 * r ^ 4 * D := by
    rw [hD, w420626]; push_cast; ring
  have w058584 : 18 * (r : ℝ) ^ 4 * D ≤ k := w352744 ▸ (by exact_mod_cast hk)
  have w732115 : D ≤ 18 * (r : ℝ) ^ 4 * D := by nlinarith
  have hsplit : w185973 p (w702044 p) r m (monomial a 1) =
      w185973 p (w702044 p) r m (monomial A 1) * monomial R 1 := by
    rw [← w180920, ← w657020 p r m R hRs, ← map_mul, monomial_mul_monomial,
      one_mul]
  have w526915 : w185973 p (w702044 p) r m (monomial A 1) ∈
      w271546 p (w732678 r m) (w702044 p) 1 (6 * r ^ 4 * v957260 p 1 A) :=
    w415901 p r m hr _ _ (w114179 le_rfl)
  rcases ha with hz | hz
  ·
    have hI : w185973 p (w702044 p) r m (monomial A 1) ∈ w433691 p (w702044 p) r m k := by
      rw [← w068547 p r m A hAs, w433691, w439130.w783971]
      refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨w910113.2 fun b hb => ?_,
        w114179 ?_⟩)
      · rw [Finset.mem_singleton.1 (support_monomial_subset hb), w519014,
          ← hAa]
        exact hz
      · rw [w519014]
        linarith
    rw [hsplit]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right hI) (w114179 ?_)
    rw [w352744]
    nlinarith [mul_nonneg (sub_nonneg.2 w807921) hD0]
  ·
    set E := w664854 p r m
    set ψ := w426601 p (w702044 p) r m w439130.v896959.v574918.v034202
    have hle : G • E ≤ R := w429865 p r m G fun v j he =>
      (hz v j he).trans_eq (Finsupp.filter_apply_pos _ _ (by simp [w680416])).symm
    set R' := R - G • E
    have hR' : G • E + R' = R := add_tsub_cancel_of_le hle
    have w076856 := w073840 (p := p) w313712 E
    have w480605 : (G : ℝ) * v957260 p 1 E + v957260 p 1 R' = v957260 p 1 R := by
      rw [← hR', w763942]
      simp only [v957260, map_nsmul, nsmul_eq_mul]
    have w578897 : 1 ≤ k := by
      refine le_trans (Nat.pos_of_ne_zero ?_) hk
      unfold w420626 w439130.v896959.w355979
      have : 0 < l + s := by omega
      positivity
    have hrel : ψ - monomial E 1 ∈ w433691 p (w702044 p) r m k := by
      have := w016003 p r m k 6 w578897
      rw [show w439130.v896959.rel r 6 = X w439130.v896959.v574918.v034202 - w439130.v896959.w464261 r from rfl, map_sub,
          map_X, map_sub, w700717] at this
      exact this
    have hψ : ψ ∈ w271546 p (w732678 r m) (w702044 p) 1 1 := by
      simpa [ψ, w426601] using w811878 (p := p) (dep := w732678 r m)
        (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (w702044 p) (w439130.v896959.v574918.v034202 : w439130.v896959.v574918 r))
    have w378552 : (monomial R (1 : w702044 p)) = monomial E 1 ^ G * monomial R' 1 := by
      rw [monomial_pow, one_pow, monomial_mul_monomial, one_mul, hR']
    set S := ∑ i ∈ Finset.range G, ψ ^ i * monomial E 1 ^ (G - 1 - i)
    have w969259 : S * (ψ - monomial E 1) = ψ ^ G - monomial E 1 ^ G := geom_sum₂_mul _ _ _
    have hS : S ∈ w271546 p (w732678 r m) (w702044 p) 1 (G + G * v957260 p 1 E) := by
      refine Submodule.sum_mem _ fun i hi => w282860
        (w294710 (w539713 hψ i) (w539713 (w114179 le_rfl) _)) ?_
      have h₁ : (i : ℝ) ≤ G := by exact_mod_cast (Finset.mem_range.1 hi).le
      have h₂ : ((G - 1 - i : ℕ) : ℝ) ≤ G := by exact_mod_cast by omega
      nlinarith
    set c := w185973 p (w702044 p) r m (monomial A 1) * monomial R' 1
    have hc : c ∈ w271546 p (w732678 r m) (w702044 p) 1 (6 * r ^ 4 * v957260 p 1 A + v957260 p 1 R') :=
      w294710 w526915 (w114179 le_rfl)
    have w378007 : (G : ℝ) ≤ D := by
      rw [hD]
      exact_mod_cast (Nat.mul_le_mul_left (w439130.v896959.w355979 m)
          (by omega : l - (2 * s + 1) ≤ 2 * (l + s))).trans
        (by ring_nf; rfl)
    have heq : w185973 p (w702044 p) r m (monomial a 1) =
        ψ ^ G * c - (ψ - monomial E 1) * (S * c) := by
      rw [hsplit, w378552]
      linear_combination c * w969259
    rw [heq, w352744]
    have w988088 := mul_nonneg (sub_nonneg.2 hAD) (by linarith : (0 : ℝ) ≤ 6 * r ^ 4 - 1)
    have w288570 := mul_nonneg (sub_nonneg.2 w807921) hD0
    have hGE := mul_nonneg (Nat.cast_nonneg G) w076856
    refine Submodule.sub_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _)) (w282860 hc ?_))
      (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (w282860 (w294710 hS hc) ?_))
    · nlinarith
    · nlinarith

theorem w031943 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ)
    (P : v129527 (w702044 p) (w158898 2 (m + 1))) (w300491 : v129527 (w702044 p) (w732678 r m)) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : w420626 r s l m ≤ k)
    (hP : P ∈ w516496 p (w702044 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s)
    (hE : ev (p := p) (w702044 p) (w158898 2 (m + 1)) (w921325 p (w702044 p) r m) P =
      (w426601 p _ r m w439130.v896959.v574918.v599770 * w426601 p _ r m w439130.v896959.v574918.v641011) ^ w685544
          r s l m * w300491) :
    w300491 ∈ (Submodule.span (w702044 p) {w426601 p _ r m w439130.v896959.v574918.v034202 ^ (w439130.v896959.w355979 m *
        (l - (2 * s + 1)))} ⊔
        w433691 p (w702044 p) r m k) *
      w271546 p (w732678 r m) _ 1 (w420626 r s l m) := by
  obtain ⟨w670035, w745764, h₁, h₂, h₃, h₄, h₅⟩ := w746216 p r s l m P hr hl hp hP
  obtain rfl := w579447 p r m _ w300491 w670035 (hE.symm.trans w745764)
  obtain ⟨hd, w941842⟩ := w503740 p r s l m w300491 hr hl h₁ h₂ h₃ h₄ h₅
  obtain ⟨hs, hsab⟩ := w862014 p r m hr _ _ w300491 (Nat.cast_nonneg _) hd w941842
  have w512847 := w029775 p r s l m P w300491 hr hl hp hP hE
  rw [← w847282 p r m w300491, (w307392 p (w702044 p) r m w300491).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [show ∀ c : w702044 p, monomial a c = c • monomial a 1 from fun c => by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  refine Submodule.smul_mem _ _ (w606862 p r s l m k hr hl hk a ?_
    (w606670.1 hsab a ha) (w512847 a ha))
  have := w606670.1 hs a ha
  push_cast at this ⊢
  linarith

end w403962.w278415
