module
public import P.M36938
public import P.M79910
public import P.M42305
public import P.M16806
public import P.M23106

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669

open MvPolynomial TrivSqZeroExt Complex w439130.w056416

namespace w997316

variable {g M : ℕ}

def w495069 (p : w144373 g) (t : w594081 g → ℂ) : w034115 g →+* DualNumber ℂ where
  toFun F := inl (w999892.v080867 p F) + inr (w999892.v080867 p (w999892.w459871 (w144373 g) t F))
  map_one' := by ext <;> simp
  map_mul' F G := by
    ext
    · simp
    · simp [Derivation.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' F G := by ext <;> simp

theorem w958995 (p : w144373 g) (t : w594081 g → ℂ) (F : w034115 g) :
    (w495069 p t F).fst = w999892.v080867 p F := by
  simp [w495069]

theorem w004710 (p : w144373 g) (t : w594081 g → ℂ) (F : w034115 g) :
    (w495069 p t F).snd = w999892.v080867 p (w999892.w459871 (w144373 g) t F) := by
  simp [w495069]

theorem w285789 (p : w144373 g) (c : w935068 g M) (t : w594081 g) :
    w999892.v080867 p (w999892.w459871 (w144373 g) (Pi.single t 1) (w252331 M c)) =
      t.elim (w667951 M (w144437 p.1) c) fun q =>
        p.1 none * (2 * Real.pi * I) * w970752 {q.1.1, q.1.2} M (w144437 p.1) 0 c := by
  rw [w252331, Derivation.leibniz, w257698]
  cases t with
  | none =>
    rw [w671088, smul_zero, zero_add, if_pos rfl, smul_eq_mul, mul_one]
    show w970752 0 M (w144437 p.1) 0 c = w667951 M (w144437 p.1) c
    rw [w667951, w639509]
  | some q =>
    rw [w360144, if_neg (Option.some_ne_none q), smul_zero, add_zero, smul_eq_mul,
      map_mul, map_smul]
    show p.1 none * ((2 * Real.pi * I) * w970752 (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (w144437 p.1) 0 c) =
      p.1 none * (2 * Real.pi * I) * w970752 (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (w144437 p.1) 0 c
    ring

end w997316

open w997316 in
public theorem w557204 : w997316 := by
  classical
  rintro g M T τ κ hτ hκ ⟨E₀, w636585⟩
  obtain ⟨p₀, w160874, w742635⟩ := w959643 hτ κ
  have hθ : ∀ c, w999892.v080867 p₀ (w252331 M c) = κ * w667951 M τ c := fun c => by
    rw [← w160874, ← w742635]
    exact w025360 M c p₀
  obtain ⟨w851021, ⟨α₀, hα₀⟩, ⟨f₀, hf₀⟩, w896551⟩ := T.w207695 τ hτ
  obtain ⟨k, _, _, -, -, hdvd⟩ := T.w860637 α₀
  have w648381 : aeval (T.cone.w420708 T.w693887 T.value τ) (T.ch k) ≠ 0 := by
    intro h0
    apply hα₀
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    simp [h0]
  obtain ⟨n, -, hn⟩ := T.w042816 k
  have w592256 : ∀ σ, ((w890875 M σ).1 : w034115 g) = ∏ s, w252331 M (σ s) := fun σ => by
    simp [w890875]
  obtain ⟨w313887, w791947⟩ : ∃ P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
      P = ∑ σ, C (n σ) * ∏ s, X (Sum.inl (T.w693887.symm (σ s))) := ⟨_, rfl⟩
  have w259574 : T.ρ w313887 = T.ρ (T.ch k) := by
    rw [hn, w791947, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_prod, w592256, map_prod]
    congr 1
    · exact eq_intCast (T.ρ.comp C) (n σ)
    · exact Finset.prod_congr rfl fun s _ => by rw [T.w527834, Equiv.apply_symm_apply]
  have w678527 : T.ch k - w313887 ∈ T.cone.I := by
    rw [← T.w442869, RingHom.mem_ker, map_sub, w259574, sub_self]
  have w248363 : ∀ y : T.cone.θ ⊕ T.cone.η → ℂ, (∀ G ∈ T.cone.I, aeval y G = 0) →
      aeval y (T.ch k) = ∑ σ, (n σ : ℂ) * ∏ s, y (Sum.inl (T.w693887.symm (σ s))) := by
    intro y hy
    have h := hy _ w678527
    rw [map_sub, sub_eq_zero] at h
    rw [h, w791947]
    simp
  have hS : (∑ σ, (n σ : ℂ) * ∏ s, w667951 M τ (σ s)) ≠ 0 := by
    rw [w248363 _ w851021] at w648381
    simpa [Cone.w420708, Cone.w060533] using w648381
  obtain ⟨h, w730680⟩ : ∃ h : w034115 g, h = ∑ σ, (n σ : w034115 g) * ∏ s, w252331 M (σ s) := ⟨_, rfl⟩
  have hh : algebraMap (w034115 g) (w951984 g) h = T.ρ (T.ch k) := by
    rw [hn, w730680, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_intCast, w592256]
  have w735866 : w999892.v080867 p₀ h =
      κ ^ Fintype.card (w935068 g 2) * ∑ σ, (n σ : ℂ) * ∏ s, w667951 M τ (σ s) := by
    rw [w730680, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_intCast, map_prod]
    simp only [hθ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  have w391891 : w999892.v080867 p₀ h ≠ 0 := by
    rw [w735866]
    exact mul_ne_zero (pow_ne_zero _ hκ) hS
  have hρ : ∀ G, ∃ (m : ℕ) (F : w034115 g), T.ρ G * algebraMap (w034115 g) (w951984 g) h ^ m =
      algebraMap (w034115 g) (w951984 g) F := by
    intro G
    obtain ⟨m, F, -, hF⟩ := T.w841136 G k
    exact ⟨m, F, by rw [hh]; exact hF⟩
  obtain ⟨Φ₀, w946323⟩ := w730732 T.ρ h hρ (w999892.v080867 p₀).toRingHom
    (isUnit_iff_ne_zero.2 w391891)
  have w440043 : ∀ G F, T.ρ G = algebraMap (w034115 g) (w951984 g) F → Φ₀ G = w999892.v080867 p₀ F := by
    intro G F hG
    simpa using w946323 G 0 F (by simpa using hG)
  let x : T.cone.θ ⊕ T.cone.η → ℂ := fun l => Φ₀ (X l)
  have w912682 : ∀ l, x l = Φ₀ (X l) := fun _ => rfl
  have hx : ∀ G, aeval x G = Φ₀ G := by
    intro G
    have h1 : (aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom = Φ₀ :=
      MvPolynomial.ringHom_ext (fun z => RingHom.congr_fun
        (RingHom.ext_int (((aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom).comp C)
          (Φ₀.comp C)) z) (fun l => by simp [w912682])
    exact RingHom.congr_fun h1 G
  have w401770 : ∀ G ∈ T.cone.I, T.ρ G = 0 := fun G hG => by
    rw [← RingHom.mem_ker, T.w442869]
    exact hG
  have hxI : ∀ G ∈ T.cone.I, aeval x G = 0 := by
    intro G hG
    rw [hx, w440043 G 0 (by rw [w401770 G hG, map_zero]), map_zero]
  have w272242 : ∀ a, x (Sum.inl a) = κ * w667951 M τ (T.w693887 a) := fun a => by
    rw [w912682, w440043 _ _ (T.w527834 a), hθ]
  have w520233 : aeval x T.root = w794249 M := by
    rw [hx, w440043 _ (algebraMap ℂ (w034115 g) (w794249 M))
      (by rw [T.w898745, IsScalarTower.algebraMap_apply ℂ (w034115 g) (w951984 g)]), AlgHom.commutes]
    rfl
  have hxW : ∀ f, aeval x (T.cone.W f) = T.c * κ ^ w277345 g * w593078 M τ (T.w322887 f) := by
    intro f
    rw [hx, w440043 _ ((T.c : w034115 g) * w725268 M (T.w322887 f)) (by rw [T.w426594, map_mul, map_natCast]),
      map_mul, map_natCast]
    rw [show w999892.v080867 p₀ (w725268 M (T.w322887 f)) =
        p₀.1 none ^ w277345 g * w593078 M (w144437 p₀.1) (T.w322887 f) from
      w629404 M (T.w322887 f) p₀, w160874, w742635]
    ring
  have hxD : ∀ E, aeval x (T.D E) = T.c * κ ^ (g + 2) * w652013 M τ E := by
    intro E
    rw [hx, w440043 _ ((T.c : w034115 g) * w829896 M E) (by rw [T.w091052, map_mul, map_natCast]),
      map_mul, map_natCast]
    rw [show w999892.v080867 p₀ (w829896 M E) =
        p₀.1 none ^ (g + 2) * w652013 M (w144437 p₀.1) E from w556697 M E p₀,
      w160874, w742635]
    ring
  have hJ₀ : w593078 M τ (T.w322887 f₀) ≠ 0 := by
    intro h0
    apply hf₀
    rw [w896551 f₀, h0, mul_zero]
  have hc : (T.c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 T.w444814.ne'
  have w783065 : aeval x (T.cone.W f₀) ≠ 0 := by
    rw [hxW]
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hκ)) hJ₀
  have w341762 : aeval x (T.D E₀) ≠ 0 := by
    rw [hxD]
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hκ)) w636585
  have hxk : aeval x (T.ch k) ≠ 0 := by
    rw [hx, w440043 _ h hh.symm]
    exact w391891
  have hN : aeval x (C (T.N₀ : ℤ) * T.ch k) ≠ 0 := by
    rw [map_mul]
    refine mul_ne_zero ?_ hxk
    simpa using T.w578742.ne'
  have hΔ : ∃ α, aeval x (T.cone.Δ α) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hle : T.cone.I ⊔ Ideal.span (Set.range T.cone.Δ) ≤
        RingHom.ker (aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom := by
      refine sup_le (fun G hG => RingHom.mem_ker.2 (hxI G hG)) (Ideal.span_le.2 ?_)
      rintro _ ⟨α, rfl⟩
      exact RingHom.mem_ker.2 (hno α)
    obtain ⟨m, hm⟩ := T.w301045 k f₀ E₀
    have h0 := RingHom.mem_ker.1 (hle hm)
    rw [map_pow] at h0
    have h1 : aeval x (C (T.N₀ : ℤ) * T.ch k * T.D E₀ * T.cone.W f₀) = 0 := IsNilpotent.eq_zero ⟨m, h0⟩
    exact (mul_ne_zero (mul_ne_zero hN w341762) w783065) (by simpa only [map_mul] using h1)
  have w637352 : ∀ t : w594081 g, ∃ V : T.cone.θ ⊕ T.cone.η → ℂ, w303889.v864413 T.cone x V ∧
      ∀ a, V (Sum.inl a) = w999892.v080867 p₀
        (w999892.w459871 (w144373 g) (Pi.single t 1) (w252331 M (T.w693887 a))) := by
    intro t
    have hu : IsUnit (w495069 p₀ (Pi.single t 1) h) := by
      rw [isUnit_iff_isUnit_fst, w958995]
      exact isUnit_iff_ne_zero.2 w391891
    obtain ⟨Φ, hΦ⟩ := w730732 T.ρ h hρ (w495069 p₀ (Pi.single t 1)) hu
    have hfst : ∀ G, (Φ G).fst = Φ₀ G := by
      intro G
      obtain ⟨m, F, hF⟩ := hρ G
      have h1 := congrArg TrivSqZeroExt.fst (hΦ G m F hF)
      have h2 := w946323 G m F hF
      rw [fst_mul, fst_pow, w958995, w958995] at h1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
      exact mul_right_cancel₀ (pow_ne_zero m w391891) (h1.trans h2.symm)
    let V : T.cone.θ ⊕ T.cone.η → ℂ := fun l => (Φ (X l)).snd
    have w087236 : ∀ G, Φ G = inl (aeval x G) + inr (∑ l, V l * aeval x (pderiv l G)) := by
      intro G
      rw [← w631971]
      have h1 : (aeval fun l => (inl (x l) + inr (V l) : DualNumber ℂ)).toRingHom = Φ := by
        refine MvPolynomial.ringHom_ext (fun z => RingHom.congr_fun (RingHom.ext_int
          (((aeval fun l => (inl (x l) + inr (V l) : DualNumber ℂ)).toRingHom).comp C) (Φ.comp C)) z)
          (fun l => ?_)
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        ext
        · simp [w912682, hfst]
        · simp [V]
      exact (RingHom.congr_fun h1 G).symm
    refine ⟨V, ?_, fun a => ?_⟩
    · intro G hG
      have h1 := hΦ G 0 0 (by rw [w401770 G hG, zero_mul, map_zero])
      rw [pow_zero, mul_one, map_zero, w087236] at h1
      simpa using congrArg TrivSqZeroExt.snd h1
    · have h1 := hΦ (X (Sum.inl a)) 0 _ (by rw [pow_zero, mul_one]; exact T.w527834 a)
      rw [pow_zero, mul_one] at h1
      rw [show V (Sum.inl a) = (Φ (X (Sum.inl a))).snd from rfl, h1, w004710]
  choose V w509353 w619123 using w637352
  let φ : Option (w574215 g) → T.cone.θ ⊕ T.cone.η := fun s => Sum.inl (T.w693887.symm (T.w322887 f₀ s))
  let A : Matrix (Option (w574215 g)) (Option (w574215 g)) ℂ := Matrix.of fun s t => V t (φ s)
  have hA : A.det ≠ 0 := by
    have h1 : A.det = w999892.v080867 p₀ (w999892.v882934 fun s => w252331 M (T.w322887 f₀ s)) := by
      rw [w999892.v882934, AlgHom.map_det]
      congr 1
      ext s t
      simp [A, φ, w619123]
    have h2 := w629404 M (T.w322887 f₀) p₀
    change w999892.v080867 p₀ (w725268 M (T.w322887 f₀)) = _ at h2
    rw [w160874, w742635, w725268, w637918, map_smul, map_mul] at h2
    rw [h1]
    intro h0
    rw [h0, mul_zero, smul_zero] at h2
    exact mul_ne_zero (pow_ne_zero _ hκ) hJ₀ h2.symm
  have w694585 : T.cone.W f₀ ∉ T.cone.I := fun hmem => w783065 (hxI _ hmem)
  let w196953 := T.w802952 T.N₀ dvd_rfl k f₀ w694585
  refine ⟨x, hxI, w272242, w520233, hxW, hxD, hΔ, fun v w573381 => ?_⟩
  let y : Option (w574215 g) → ℂ := fun s => v (φ s)
  let cf : Option (w574215 g) → ℂ := Matrix.mulVec A⁻¹ y
  let w : T.cone.θ ⊕ T.cone.η → ℂ := fun l => v l - ∑ t, cf t * V t l
  have hw : w303889.v864413 T.cone x w := by
    intro G hG
    have h1 : ∑ l, w l * aeval x (pderiv l G) =
        ∑ l, v l * aeval x (pderiv l G) - ∑ t, cf t * ∑ l, V t l * aeval x (pderiv l G) := by
      simp only [w, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, w573381 G hG]
    simp [w509353 _ G hG]
  have w539986 : Matrix.mulVec A cf = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]
  have w667744 : ∀ s, w (φ s) = 0 := by
    intro s
    have h2 := congrFun w539986 s
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply] at h2
    show v (φ s) - _ = 0
    rw [sub_eq_zero, show v (φ s) = y s from rfl, ← h2]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hw0 := w491618 x w hxI hw (C (T.N₀ : ℤ) * T.ch k) (T.cone.W f₀) hN w783065 φ w196953 w667744
  have hv' : ∀ l, v l = ∑ t, cf t * V t l := fun l => sub_eq_zero.1 (congrFun hw0 l)
  refine ⟨cf none / κ, ∑ q, (cf (some q) * κ * (2 * Real.pi * I) / 2) • w629181 q,
    w771841 _, fun a => ?_⟩
  have hsum := w450378 (fun q => cf (some q) * κ * (2 * Real.pi * I))
    (fun j k => w970752 {j, k} M τ 0 (T.w693887 a)) (fun j k => by rw [Multiset.pair_comm])
  rw [hsum, hv', Fintype.sum_option, w272242]
  simp only [w619123, w285789, Option.elim_none, Option.elim_some, w160874, w742635]
  congr 1
  · field_simp
  · exact Finset.sum_congr rfl fun _ _ => by ring

end w439130.w611278.w960669
