import P.M25941
import P.M11982
import P.M08780
import P.M09994
import P.M84491
import P.M51343

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w399838.C.w812906
open Matrix MvPolynomial w581521 w581521.w704916 w581521.w704916.P w581521.L
open w933418 (v088177)
open Ideal.Quotient (mk mk_surjective)
variable {s : v088177} {B B₁ U U' : Type} [CommRing B] [CommRing B₁] [CommRing U] [CommRing U'] (P : w544874 B s.N s.m) (m : ℕ)
  (J : Fin s.N → Fin s.N × Fin s.N)

def w464112 (g : w427199 s.N U) : w427199 s.N U :=
  of fun b c => if s.w b = 1 then ∑ k, (s.L.c c (J b).1 k : U) * g k (J b).2 else if b = c then 1 else 0
def w498182 (g : w427199 s.N U) : U := m * (2 * (w825663 s.L U).det) * (g.det * (w464112 J g).det)
abbrev w249891 (s : v088177) := Option (Fin s.N × Fin s.N)
abbrev w529675 (s : v088177) := Option (Fin s.N ⊕ Option (Fin s.N) × Fin s.N × Fin s.N)
def w656176 (y : w249891 s → U) : w427199 s.N U := of fun i j => y (some (i, j))
def w228561 (φ : B →+* U) (n : Fin s.N → U) (y : w249891 s → U) : w529675 s → U
  | none => y none * w498182 m J (w656176 y) - 1
  | some (.inl b) => if s.w b = 1 then y (some (J b)) - n b else 0
  | some (.inr (none, p)) => (w656176 y * P.ad φ (φ ∘ P.h) - w454723 s U * w656176 y) p.1 p.2
  | some (.inr (some i, p)) => (w656176 y * (P.c i).map φ - ad s.L U (fun a => w656176 y a i) * w656176 y) p.1 p.2
def w421579 (φ : B →+* U) (n : Fin s.N → U) (g : w427199 s.N U) : Prop :=
  w452882 P φ g ∧ (∀ b, s.w b = 1 → g (J b).1 (J b).2 = n b) ∧ IsUnit (w498182 m J g)
theorem w576178 (g : w427199 s.N U) (a : w295602 s.N U) (i j) : (ad s.L U a * g) i j = ∑ c, (∑ k, (s.L.c c i k : U) * g k j) * a c := by
  rw [ad, Matrix.sum_mul, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [smul_mul_assoc, mul_comm]; rfl
theorem w251542 (g : w427199 s.N U) (a : w295602 s.N U) (b) :
    (w464112 J g *ᵥ a) b = if s.w b = 1 then (ad s.L U a * g) (J b).1 (J b).2 else a b := by
  split_ifs with h <;> simp [w464112, h, mulVec, dotProduct, w576178]
theorem w142603 (L : w148367 s.N) (ψ : U →+* U') : ψ (w825663 L U).det = (w825663 L U').det := (ψ.map_det _).trans (congrArg det (by ext; simp [w825663]))
theorem w897468 (ψ : U →+* U') (g : w427199 s.N U) : ψ (w498182 m J g) = w498182 m J (g.map ψ) := by
  have a : ψ.mapMatrix (w825663 s.L U) = w825663 s.L U' := by ext; simp [w825663]
  have b : ψ.mapMatrix (w464112 J g) = w464112 J (g.map ψ) := by ext; simp [w464112, apply_ite ψ]
  simp only [w498182, map_mul, map_natCast, map_ofNat, RingHom.map_det, a, b]
  rfl
variable {P m J} {φ : B →+* U} {n : Fin s.N → U} {y y' : w249891 s → U} {g g' : w427199 s.N U}
theorem w576002 (ψ : U →+* U') (i) : ψ (w228561 P m J φ n y i) = w228561 P m J (ψ.comp φ) (ψ ∘ n) (ψ ∘ y) i := by
  rcases i with _ | b | ⟨_ | i, p⟩
  · simp only [w228561, map_sub, map_mul, map_one, w897468]; rfl
  · simp [w228561, apply_ite ψ]
  · refine congrFun₂ (show (_ - _ : w427199 s.N U).map ψ = _ - _ by
      rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, w459534, w526196]; rfl) p.1 p.2
  · refine congrFun₂ (show (_ - _ : w427199 s.N U).map ψ = _ - _ by
      rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, w600122]; rfl) p.1 p.2
theorem w235824 (h : w228561 P m J φ n y = 0) (ψ : U →+* U') : w228561 P m J (ψ.comp φ) (ψ ∘ n) (ψ ∘ y) = 0 :=
  funext fun i => (w576002 ψ i).symm.trans ((congrArg ψ (congrFun h i)).trans (map_zero ψ))
theorem w440805 (h : IsUnit (w498182 m J g)) : IsUnit (m : U) ∧ w265173 s U ∧ IsUnit g.det ∧ IsUnit (w464112 J g).det := by
  simpa only [w498182, w265173, IsUnit.mul_iff, and_assoc] using h
theorem v458770 (h : w228561 P m J φ n y = 0) : w421579 P m J φ n (w656176 y) :=
  have u : IsUnit (w498182 m J (w656176 y)) := .of_mul_eq_one_right _ (sub_eq_zero.1 (congrFun h none))
  ⟨w898019 ((isUnit_iff_isUnit_det _).2 (w440805 u).2.2.1)
    (fun i => sub_eq_zero.1 (Matrix.ext fun a b => congrFun h (some (.inr (some i, a, b)))))
    (sub_eq_zero.1 (Matrix.ext fun a b => congrFun h (some (.inr (none, a, b))))),
    fun b e => sub_eq_zero.1 ((if_pos e).symm.trans (congrFun h (some (.inl b)))), u⟩
theorem w421579.ex (h : w421579 P m J φ n g) : ∃ y, w656176 y = g ∧ w228561 P m J φ n y = 0 := by
  obtain ⟨u, e⟩ := h.2.2.exists_left_inv
  refine ⟨(·.elim u fun p => g p.1 p.2), rfl, funext fun i => ?_⟩
  rcases i with _ | b | ⟨_ | i, p⟩
  · exact sub_eq_zero.2 e
  · exact ite_eq_right_iff.2 fun o => sub_eq_zero.2 (h.2.1 b o)
  · exact congrFun₂ (sub_eq_zero.2 h.1.2.2) p.1 p.2
  · exact congrFun₂ (sub_eq_zero.2 (w061120 h.1 i)) p.1 p.2
theorem w898611 (h : w228561 P m J φ n y = 0) (h' : w228561 P m J φ n y' = 0) (e : w656176 y = w656176 y') : y = y' := funext fun j => by
  rcases j with _ | p
  · exact (v458770 h').2.2.mul_right_cancel ((e ▸ sub_eq_zero.1 (congrFun h none)).trans (sub_eq_zero.1 (congrFun h' none)).symm)
  · exact congrFun₂ e p.1 p.2
theorem w649998 {b : Fin s.N} (h : s.w b ≠ 1) : (((s.w b : ℕ) : U) - 1) * (((s.w b : ℕ) : U) - 1) = 1 := by
  generalize s.w b = k at h
  fin_cases k
  · simp
  · exact absurd rfl h
  · norm_num
section
variable {I : Ideal U} (hI : I * I = ⊥)
local notation "q" => RingHom.mapMatrix (mk I)
theorem w838496 {M : w427199 s.N U} {x : w295602 s.N U} {i} (h : ∀ j, M i j * x j ∈ I) : (M *ᵥ x) i ∈ I :=
  show ∑ j, M i j * x j ∈ I from I.sum_mem fun j _ => h j
theorem w274802 {a : w295602 s.N U} (h : ∀ i, a i ∈ I) : q (ad s.L U a) = 0 := (w600122 _ a).trans (by
  rw [show mk I ∘ a = 0 from funext fun i => Ideal.Quotient.eq_zero_iff_mem.2 (h i)]; exact (w447472 _ _).map_zero)
include hI
theorem v584265 (h : w421579 P m J φ n g) (h' : w421579 P m J φ n g') (e : q g = q g') : g = g' := by
  obtain ⟨-, ⟨-, k⟩, u, v⟩ := w440805 h'.2.2
  obtain ⟨-, a1, a2⟩ := w161254 h.1 h'.1
  have a3 := nonsing_inv_mul_cancel_right g' g u
  have w560602 : q (g * g'⁻¹) = 1 := by rw [map_mul, e, ← map_mul, mul_nonsing_inv _ u, map_one]
  obtain ⟨D, hD⟩ : ∃ D, g * g'⁻¹ = 1 + D := ⟨_, (add_sub_cancel _ _).symm⟩
  rw [hD] at a1 a2 a3 w560602
  rw [map_add, map_one, add_eq_left] at w560602
  obtain ⟨a, rfl⟩ := v668078 k (δ := D) fun x => by
    have := a1 x
    rw [add_mulVec, one_mulVec, w512220, add_mul, add_mul, mul_add, mul_add, v385319 hI (w274802 (a := D *ᵥ x) fun i => w838496 fun j =>
      I.mul_mem_right _ (v556037.1 w560602 i j)) w560602] at this
    linear_combination (norm := noncomm_ring) -this
  have w531508 : w454723 s U *ᵥ a = 0 := w046210 k ((w587337 s a).trans (Eq.trans (by linear_combination (norm := noncomm_ring) -a2)
    (w447472 _ _).map_zero.symm))
  have : a = 0 := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 v) (funext fun b => by
    rw [mulVec_zero, w251542]
    split_ifs with o
    · have := congrFun₂ a3 (J b).1 (J b).2
      rwa [add_mul, one_mul, Matrix.add_apply, h.2.1 b o, h'.2.1 b o, add_eq_left] at this
    · rw [← one_mul (a b), ← w649998 o, mul_assoc, show _ * a b = 0 from (mulVec_diagonal _ _ _).symm.trans (congrFun w531508 b), mul_zero]
      rfl)
  rw [← a3, this, w945512, map_zero, add_zero, one_mul]
theorem w620623 (ok : P.v364617) {G : w427199 s.N (U ⧸ I)} (h : w421579 P m J ((mk I).comp φ) (mk I ∘ n) G) : ∃ g, w421579 P m J φ n g ∧ q g = G := by
  have un {g : w427199 s.N U} (e : q g = G) : IsUnit (w498182 m J g) := w427005 I ((sq I).trans hI) _ (by
    rw [w897468]; exact (show g.map (mk I) = G from e) ▸ h.2.2)
  choose g₀ e using fun i j => mk_surjective (G i j)
  obtain rfl : (of g₀).map (mk I) = G := Matrix.ext e
  obtain ⟨g, gi, c⟩ := w115331 s B U P φ ok (w440805 (un (g := of g₀) rfl)).2.1 I _ hI h.1
  have c := sub_eq_zero.1 ((map_sub q _ _).symm.trans (v556037.2 c))
  obtain ⟨a, ha, hb⟩ : ∃ a, (∀ i, a i ∈ I) ∧ w464112 J g *ᵥ a = fun b => if s.w b = 1 then n b - g (J b).1 (J b).2 else 0 :=
    ⟨(w464112 J g)⁻¹ *ᵥ fun b => if s.w b = 1 then n b - g (J b).1 (J b).2 else 0, fun i => w838496 fun b => I.mul_mem_left _ (by
      split_ifs with o
      exacts [Ideal.Quotient.eq.1 ((h.2.1 b o).symm.trans (congrFun₂ c _ _).symm), zero_mem _]),
      by rw [mulVec_mulVec, mul_nonsing_inv _ (w440805 (un c)).2.2.2, one_mulVec]⟩
  have hb b := (w251542 J g a b).symm.trans (congrFun hb b)
  have d := w274802 ha
  have o : q (1 + ad s.L U a) = 1 := by rw [map_add, d, add_zero, map_one]
  have c' : q ((1 + ad s.L U a) * g) = (of g₀).map (mk I) := by rw [map_mul, o, one_mul]; exact c
  refine ⟨_, ⟨w768845 gi ⟨w936885 hI (o ▸ isUnit_one), fun x => ?_, ?_⟩, fun b e => ?_, un c'⟩, c'⟩
  · have e1 := v385319 hI (show q (ad s.L U a * ad s.L U x - ad s.L U x * ad s.L U a) = 0 by simp only [map_sub, map_mul, d]; simp) d
    rw [add_mulVec, one_mulVec, w512220, w343292]
    linear_combination (norm := noncomm_ring) -e1
  · have e1 := w587337 s a
    rw [show w454723 s U *ᵥ a = 0 from funext fun b => (mulVec_diagonal _ _ _).trans (by
      by_cases e : s.w b = 1
      · simp [e]
      · simp [show a b = 0 by simpa only [if_neg e] using hb b]), w945512, map_zero] at e1
    linear_combination (norm := noncomm_ring) e1
  · have := hb b
    rw [if_pos e, if_pos e] at this
    rw [add_mul, one_mul, Matrix.add_apply, this, add_sub_cancel]
end
section
variable (P m J) (φ : B →+* B₁) (n : Fin s.N → B₁)
abbrev w097933 := MvPolynomial (w249891 s) B₁ ⧸ Ideal.span (Set.range (w228561 P m J ((C : B₁ →+* MvPolynomial (w249891 s) B₁).comp φ) (C ∘ n) X))
def w597710 (j : w249891 s) : w097933 P m J φ n := mk _ (X j)
def w609057 : B₁ →+* w097933 P m J φ n := algebraMap _ _
theorem w641721 : w228561 P m J ((w609057 P m J φ n).comp φ) (w609057 P m J φ n ∘ n) (w597710 P m J φ n) = 0 := funext fun i =>
  (w576002 (φ := C.comp φ) (n := C ∘ n) (y := X) (mk _) i).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))
variable {P m J φ n}
theorem v003294 (c : B₁ →+* U) (h : w228561 P m J (c.comp φ) (c ∘ n) y = 0) :
    ∃ θ : w097933 P m J φ n →+* U, θ.comp (w609057 P m J φ n) = c ∧ θ ∘ w597710 P m J φ n = y := by
  have a : (eval₂Hom c y).comp C = c := RingHom.ext (eval₂Hom_C c y)
  have b : eval₂Hom c y ∘ X = y := funext (eval₂Hom_X' c y)
  exact ⟨Ideal.Quotient.lift _ (eval₂Hom c y) (Ideal.span_le (I := RingHom.ker _) |>.2 (Set.range_subset_iff.2 fun i =>
    (w576002 _ i).trans (by rw [← RingHom.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, a, b, h]; rfl))), a, b⟩
theorem w116378 {θ θ' : w097933 P m J φ n →+* U} (a : θ.comp (w609057 P m J φ n) = θ'.comp (w609057 P m J φ n))
    (b : θ ∘ w597710 P m J φ n = θ' ∘ w597710 P m J φ n) : θ = θ' :=
  Ideal.Quotient.ringHom_ext (ringHom_ext (RingHom.congr_fun a) (congrFun b))
theorem w894790 (θ : w097933 P m J φ n →+* U) {c : B₁ →+* U} (e : θ.comp (w609057 P m J φ n) = c) :
    w228561 P m J (c.comp φ) (c ∘ n) (θ ∘ w597710 P m J φ n) = 0 := e ▸ w235824 (w641721 P m J φ n) θ
variable (m J φ n) in
theorem v508129 (ok : P.v364617) : (w609057 P m J φ n).Etale := RingHom.etale_algebraMap.2 ⟨Algebra.FormallyEtale.iff_comp_bijective.2
    fun U _ _ I hI => ⟨fun θ θ' e => ?_, fun θ => ?_⟩, .quotient (Submodule.fg_span (Set.finite_range _))⟩
where finally
  · have a := w894790 θ.toRingHom θ.comp_algebraMap
    have b := w894790 θ'.toRingHom θ'.comp_algebraMap
    exact AlgHom.coe_ringHom_injective (w116378 (θ.comp_algebraMap.trans θ'.comp_algebraMap.symm)
      (w898611 a b (v584265 ((sq I).symm.trans hI) (v458770 a) (v458770 b) (Matrix.ext fun i j => AlgHom.congr_fun e _))))
  · have a := w894790 θ.toRingHom (c := (mk I).comp (algebraMap B₁ U)) θ.comp_algebraMap
    obtain ⟨g, h', e⟩ := w620623 (φ := (algebraMap B₁ U).comp φ) (n := algebraMap B₁ U ∘ n) ((sq I).symm.trans hI) ok (v458770 a)
    obtain ⟨y, rfl, h⟩ := h'.ex
    obtain ⟨η, c, rfl⟩ := v003294 _ h
    exact ⟨⟨η, RingHom.congr_fun c⟩, AlgHom.coe_ringHom_injective (w116378 ((AlgHom.comp_algebraMap _).trans θ.comp_algebraMap.symm)
      (w898611 (w235824 h (mk I)) a e))⟩
end
theorem w052977 {K : Type} [Field K] {g : w427199 s.N K} (u : IsUnit g) (k : IsUnit (w825663 s.L K).det) : ∃ J, (w464112 J g).det ≠ 0 := by
  let v (p : Fin s.N × Fin s.N) (c : {b // s.w b = 1}) : K := ∑ k, (s.L.c c p.1 k : K) * g k p.2
  have e (a : w295602 s.N K) (h : ∀ b, s.w b ≠ 1 → a b = 0) (p) : v p ⬝ᵥ (fun c => a c) = (ad s.L K a * g) p.1 p.2 := by
    rw [w576178, ← Fintype.sum_subtype_add_sum_subtype (s.w · = 1), Finset.sum_eq_zero fun (c : {b // ¬s.w b = 1}) _ => by
      rw [h _ c.2, mul_zero], add_zero]
    rfl
  have top : Submodule.span K (Set.range v) = ⊤ := by_contra fun o => by
    obtain ⟨f, w085608, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 o)
    let a (b : Fin s.N) : K := if h : s.w b = 1 then f fun j => if ⟨b, h⟩ = j then 1 else 0 else 0
    have r (z) : f z = z ⬝ᵥ fun c => a c := (f.pi_apply_eq_sum_univ z).trans (Finset.sum_congr rfl fun c _ => by simp [a, c.2])
    have : a = 0 := w046210 k (u.mul_right_cancel (Matrix.ext fun i j => by
      rw [← e a (fun b o => dif_neg o) (i, j), ← r, hf (Submodule.subset_span ⟨_, rfl⟩), w945512, map_zero, zero_mul]; rfl))
    exact w085608 (LinearMap.ext fun z => (r z).trans (by simp [this]))
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  let ε := Fintype.equivFinOfCardEq (α := {b // s.w b = 1}) (n := Module.finrank K (Submodule.span K (Set.range v))) (by rw [top]; simp)
  choose j hj using f1
  refine ⟨fun b => if h : s.w b = 1 then j (ε ⟨b, h⟩) else (b, b), fun o => ?_⟩
  obtain ⟨a, a0, h⟩ := exists_mulVec_eq_zero_iff.2 o
  have h b := (w251542 _ g a b).symm.trans (congrFun h b)
  have z b (o : s.w b ≠ 1) : a b = 0 := (if_neg o).symm.trans (h b)
  have : (fun c : {b // s.w b = 1} => a c) = 0 := mulVec_injective_of_isUnit (linearIndependent_rows_iff_isUnit.1
    (show LinearIndependent K (of (f ∘ ε)).row from f2.comp ε ε.injective)) (funext fun b => by
      have := h b
      rw [if_pos b.2, dif_pos b.2, ← e a z, hj] at this
      rw [mulVec_zero]; exact this)
  exact a0 (funext fun b => if o : s.w b = 1 then congrFun this ⟨b, o⟩ else z b o)
theorem w695119 {d : Derivation ℤ U U} {a : w295602 s.N U} (h : w421579 P m J φ n g) (z : ∀ b, d (n b) = 0) (c : w915899 P φ g d a) :
    w464112 J g *ᵥ a = fun b => if s.w b = 1 then (g * P.v748064 φ d) (J b).1 (J b).2 else
      (((s.w b : ℕ) : U) - 1) * (g *ᵥ (d ∘ φ ∘ P.h - P.v748064 φ d *ᵥ φ ∘ P.h)) b := funext fun b => by
  rw [w251542]
  split_ifs with o
  · rw [← c.2, Matrix.add_apply, map_apply, h.2.1 b o, z, zero_add]
  have e : d ∘ (g *ᵥ φ ∘ P.h) = 0 := w046210 (w440805 h.2.2).2.1.2 (by rw [← w850367, w630098 h.1, w527832, w945512, map_zero])
  have e' : d ∘ (g *ᵥ φ ∘ P.h) = g.map d *ᵥ φ ∘ P.h + g *ᵥ d ∘ φ ∘ P.h :=
    funext fun i => congrFun₂ (w130238 d g (of fun i (_ : Unit) => φ (P.h i))) i ()
  rw [e, eq_sub_of_add_eq c.2, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w605519, w630098 h.1] at e'
  rw [show g *ᵥ (d ∘ φ ∘ P.h - P.v748064 φ d *ᵥ φ ∘ P.h) = w454723 s U *ᵥ a by rw [mulVec_sub]; linear_combination -e', w454723, mulVec_diagonal,
    ← mul_assoc, w649998 o, one_mul]

variable {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {S : Finset (w427199 s.N ℚ)}
variable (P 𝒬 S) in
structure w947202 : Prop where
  ok : P.v364617
  kl : IsUnit (w825663 s.L ℂ).det
  ex : ∀ ε : B →+* ℂ, ∃ g, v463352 P 𝒬 ε g
  out : ∀ (ε : B →+* ℂ) g, w452882 P ε g → ∃ δ ∈ S, ∀ Q ∈ 𝒬, w079134 P ε g Q = MvPolynomial.map (Rat.castHom ℂ) (w153021 δ Q)
variable (𝒬 S) in
def w534867 (k : Type) [Field k] : Prop := ∀ δ ∈ S, ∀ Q ∈ 𝒬, ∀ e, (((w153021 δ Q).coeff e).num : k) = 0 → (w153021 δ Q).coeff e = 0
theorem w859524 : w534867 𝒬 S ℂ := fun _ _ _ _ _ h => Rat.num_eq_zero.1 (Int.cast_eq_zero.1 h)
theorem w930330 (gi : w452882 P φ g) (ψ : U →+* U') : v463352 P 𝒬 (ψ.comp φ) (g.map ψ) ↔ ∀ Q ∈ 𝒬, ∀ e, ψ ((w079134 P φ g Q).coeff e) = 0 :=
  (and_iff_right (w173002 P gi ψ)).trans (forall₂_congr fun Q _ => by
    rw [← w753807 P (w173002 P gi ψ).1, ← w299587 P φ g gi.1, MvPolynomial.ext_iff]
    simp only [coeff_map]
    rfl)
variable (P 𝒬 J) in
def w897359 (ε : B →+* ℂ) (n : Fin s.N → ℂ) (y : w249891 s → ℂ) : Prop := w228561 P 1 J ε n y = 0 ∧ v463352 P 𝒬 ε (w656176 y)
variable (hy : w947202 P 𝒬 S)
include hy
theorem w803665 (gi : w452882 P φ g) : ∃ r : U, (∀ θ : U →+* ℂ, θ r ≠ 0 → v463352 P 𝒬 (θ.comp φ) (g.map θ)) ∧
    ∀ (k : Type) [Field k] (θ : U →+* k), w534867 𝒬 S k → v463352 P 𝒬 (θ.comp φ) (g.map θ) → θ r ≠ 0 := by
  classical
  choose! Q hQ e he using fun δ (h : ∃ Q ∈ 𝒬, ∃ e, (w153021 δ Q).coeff e ≠ 0) => h
  refine ⟨∏ δ ∈ S with ∃ Q ∈ 𝒬, ∃ e, (w153021 δ Q).coeff e ≠ 0, (((w153021 δ (Q δ)).coeff (e δ)).den * (w079134 P φ g (Q δ)).coeff (e δ) -
    ((w153021 δ (Q δ)).coeff (e δ)).num), fun θ h => ?_, fun k _ θ z h => ?_⟩
  · obtain ⟨δ, d, o⟩ := hy.out _ _ (w173002 P gi θ)
    have o Q (q : Q ∈ 𝒬) e : θ ((w079134 P φ g Q).coeff e) = ((w153021 δ Q).coeff e : ℚ) := by
      rw [← coeff_map, w299587 P φ g gi.1, o Q q, coeff_map]; rfl
    refine (w930330 gi θ).2 fun Q' q e' => by_contra fun u => h ?_
    have b : ∃ Q ∈ 𝒬, ∃ e, (w153021 δ Q).coeff e ≠ 0 := ⟨Q', q, e', fun v => u (by rw [o Q' q, v, Rat.cast_zero])⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨d, b⟩) ?_
    rw [map_sub, map_mul, o _ (hQ δ b), map_natCast, map_intCast, sub_eq_zero]
    exact_mod_cast Rat.den_mul_eq_num _
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun δ d => ?_
    obtain ⟨d, b⟩ := Finset.mem_filter.1 d
    rw [map_sub, map_mul, (w930330 gi θ).1 h _ (hQ δ b), mul_zero, zero_sub, neg_ne_zero, map_intCast]
    exact mt (z δ d _ (hQ δ b) _) (he δ b)
theorem w281308 {φ : B →+* B₁} {n : Fin s.N → B₁} (c : B₁ →+* ℂ) {y} (h : w897359 P J 𝒬 (c.comp φ) (c ∘ n) y) :
    ∃ (r : w097933 P 1 J φ n) (b : B₁), c b ≠ 0 ∧ (∀ (θ : w097933 P 1 J φ n →+* ℂ) x, θ.comp (w609057 P 1 J φ n) = x → θ r ≠ 0 →
      w897359 P J 𝒬 (x.comp φ) (x ∘ n) (θ ∘ w597710 P 1 J φ n)) ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (x : B₁ →+* k), x b ≠ 0 →
        ∃ θ : w097933 P 1 J φ n →+* k, θ.comp (w609057 P 1 J φ n) = x ∧ θ r ≠ 0 := by
  obtain ⟨θ, rfl, rfl⟩ := v003294 c h.1
  obtain ⟨r, r1, r2⟩ := w803665 hy (v458770 (w641721 P 1 J φ n)).1
  obtain ⟨b, w747348, w583709⟩ := w167885.R.w955998 (v508129 1 J φ n hy.ok) r _ (RingHom.ker_isPrime θ) (r2 ℂ θ w859524 h.2)
  exact ⟨r, b, w747348, fun η x e u => ⟨w894790 η e, e ▸ r1 η u⟩, w583709⟩
theorem v434556 (ε : B →+* ℂ) : ∃ J, ∃ b : MvPolynomial (Fin s.N) ℂ, b ≠ 0 ∧ ∀ n, eval n b ≠ 0 → ∃ y, w897359 P J 𝒬 ε n y := by
  obtain ⟨g, h⟩ := hy.ex ε
  obtain ⟨J, d⟩ := w052977 h.1.1 hy.kl
  obtain ⟨y, rfl, e⟩ := w421579.ex (m := 1) (J := J) ⟨h.1, fun _ _ => rfl, ((Nat.cast_ne_zero.2 one_ne_zero).isUnit.mul
    (two_ne_zero.isUnit.mul hy.kl)).mul (((isUnit_iff_isUnit_det _).1 h.1.1).mul d.isUnit)⟩
  have a (n : Fin s.N → ℂ) : (eval n).comp (C.comp ε) = ε ∧ eval n ∘ X = n := ⟨RingHom.ext fun _ => eval_C _, funext eval_X⟩
  obtain ⟨r, b, w747348, w583709, w462446⟩ := w281308 hy (φ := C.comp ε) (n := X) (eval _) (by rw [(a _).1, (a _).2]; exact ⟨e, h⟩)
  refine ⟨J, b, fun o => w747348 (o ▸ map_zero _), fun n u => ?_⟩
  obtain ⟨θ, u, v⟩ := w462446 ℂ _ u
  have := w583709 θ _ u v
  rw [(a _).1, (a _).2] at this
  exact ⟨_, this⟩
variable [IsDomain B] [CharZero B] [Algebra.FiniteType ℤ B]
theorem v738330 {G : Set (Fin s.N → ℕ)} (hG : ∀ ε : B →+* ℂ, ∃ J, ∃ n ∈ G, ∃ y, w897359 P J 𝒬 ε (Nat.cast ∘ n) y) : ∃ M : ℤ, M ≠ 0 ∧
    ∀ (V : ValuationSubring ℂ) (x : B →+* V), IsUnit (M : V) → ∃ J, ∃ n ∈ G, ∃ y, (∀ j, y j ∈ V) ∧
      w897359 P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y := by
  obtain ⟨M, M0, h⟩ : ∃ M : ℤ, M ≠ 0 ∧ (M : B) ∈ Ideal.span {b | ∀ (V : ValuationSubring ℂ) (x : B →+* V), IsUnit (x b) →
      ∃ J, ∃ n ∈ G, ∃ y, (∀ j, y j ∈ V) ∧ w897359 P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y} := by
    by_contra! o
    obtain ⟨ε, o⟩ := w523794 _ o
    obtain ⟨J, n, hn, y, h⟩ := hG ε
    have a (x : B →+* ℂ) : x ∘ Nat.cast ∘ n = Nat.cast ∘ n := funext fun _ => map_natCast _ _
    obtain ⟨r, b, w747348, w583709, w462446⟩ := w281308 hy (φ := .id B) (n := Nat.cast ∘ n) ε (a ε ▸ h)
    refine w747348 (o (Ideal.subset_span fun V x u => ?_))
    have := w167885.R.w112356 (V := V)
    obtain ⟨θ, c, v⟩ := w462446 _ ((IsLocalRing.residue V).comp x) (u.map (IsLocalRing.residue V)).ne_zero
    obtain ⟨η, ⟨rfl, rfl⟩, -⟩ := w167885.R.w302089 (v508129 1 J _ _ hy.ok) V x θ c
    exact ⟨J, n, hn, _, fun j => (η _).2, a _ ▸ w583709 (V.subtype.comp η) _ rfl fun z => v (by
      rw [RingHom.comp_apply, show η r = 0 from Subtype.ext z, map_zero])⟩
  exact ⟨M, M0, fun V x u => by_contra fun o => (Ideal.span_le (I := (IsLocalRing.maximalIdeal V).comap x)).2
    (by exact fun b q v => o (q V x v)) h (map_intCast x M ▸ u)⟩
theorem w366866 (w942729 : φ.Etale) (gi : w452882 P φ g) {k : Type} [Field k] (θ : U →+* k) (z : w534867 𝒬 S k) (h : v463352 P 𝒬 (θ.comp φ) (g.map θ)) :
    ∃ r, θ r ≠ 0 ∧ ∀ (U' : Type) [CommRing U'] (ψ : U →+* U'), IsRegular (ψ r) → v463352 P 𝒬 (ψ.comp φ) (g.map ψ) := by
  obtain ⟨r, r1, r2⟩ := w803665 hy gi
  have w942729 := (φ.etale_iff_formallyUnramified_and_smooth.1 w942729).2
  have := Algebra.FiniteType.isNoetherianRing ℤ B
  have := w057691 w597847 φ w942729
  have := w727308 φ (RingHom.smooth_def.1 w942729).2
  refine ⟨r, r2 k θ z h, fun U' _ ψ u => (w930330 gi ψ).2 fun Q q e => u.left.mul_left_eq_zero_iff.1 ?_⟩
  rw [← map_mul, w924235 (w822501 φ w942729) (r * _) fun η => ?_, map_zero]
  rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
  exact fun v => (w930330 gi η).1 (r1 η v) Q q e
theorem w497288 {p e : ℕ} (hp : p.Prime) (he : 0 < e) {k : Type} [Field k] [CharP k p] {x : B →+* k} (hx : ∀ a, x a ^ p ^ e = x a)
    {g : w427199 s.N k} (h : v463352 P 𝒬 x g) (un : w265173 s k) (z : w534867 𝒬 S k) (lang : ∀ g : w427199 s.N k, Lie.v298013 s.L g → Commute g (w454723 s k) →
      (∀ Q ∈ 𝒬, w582664 (Int.castRingHom k) g Q = map (Int.castRingHom k) Q) → ∃ u : w427199 s.N k, Lie.v298013 s.L u ∧ Commute u (w454723 s k) ∧
        (∀ Q ∈ 𝒬, w582664 (Int.castRingHom k) u Q = map (Int.castRingHom k) Q) ∧ u.map (· ^ p ^ e) * g = u) :
    ∃ (U : Type) (_ : CommRing U) (ι : B →+* U) (g : w427199 s.N U) (y : U →+* k), ι.Etale ∧ v463352 P 𝒬 ι g ∧ y.comp ι = x ∧
      ∀ r, y r ^ p ^ e = y r := by
  have := ExpChar.prime (R := k) hp
  have fx : (iterateFrobenius k p e).comp x = x := RingHom.ext hx
  have h' := fx ▸ w959692 h (iterateFrobenius k p e)
  obtain ⟨a1, a2, a3⟩ := w161254 h'.1 h.1
  obtain ⟨u, u1, w780697, w991243, u4⟩ := lang _ ⟨a1, a2⟩ a3 fun Q q => by
    rw [w395298, h'.2 Q q]; exact sub_eq_zero.1 ((w753807 P h.1.1).2 (h.2 Q q))
  have i : v463352 P 𝒬 x (u * g) := ⟨w768845 h.1 ⟨u1.1, u1.2, w780697⟩, fun Q q => by rw [w395298, w991243 Q q, ← w538306, h.2 Q q]⟩
  have f : (u * g).map (iterateFrobenius k p e) = u * g := by
    conv_rhs => rw [← u4, mul_assoc, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 h.1.1)]
    exact Matrix.map_mul
  obtain ⟨y, ⟨rfl, y2⟩, w501625⟩ := w690961 P (C ((2 * (w825663 s.L ℤ).det.natAbs : ℕ) : B) * 1) x _ i.1 (by
    have : (w825663 s.L k).det = ((w825663 s.L ℤ).det : k) := ((Int.castRingHom k).map_det _).symm
    rw [mul_one, eval₂Hom_C, map_natCast, Nat.cast_mul]
    refine un.1.mul (Ne.isUnit fun o => un.2.ne_zero ?_)
    rw [this, ← Int.sign_mul_natAbs (det _), Int.cast_mul, Int.cast_natCast, o, mul_zero])
  obtain ⟨U, _, ψ, η, w747348, rfl, w462446⟩ := w484706 B _ k _ y p e hp he (w293354 w115331 P hy.ok 1 _
    (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _))) (dvd_mul_right _ _)) (RingHom.congr_fun
      (w501625 ((iterateFrobenius k p e).comp y) ⟨fx, (congrArg (·.map (iterateFrobenius k p e)) y2).trans f⟩))
  obtain ⟨r, r1, r2⟩ := w366866 hy w747348 (w173002 P (w745556 P _) ψ) η z (y2 ▸ i :)
  have c := IsLocalization.Away.lift_comp (S := Localization.Away r) r r1.isUnit
  exact ⟨Localization.Away r, _, _, _, _, w167885.R.w961045 w747348 (RingHom.etale_algebraMap.2 (.of_isLocalizationAway r)),
    r2 _ _ (IsLocalization.Away.algebraMap_isUnit r).isRegular, RingHom.ext fun _ => RingHom.congr_fun c _, RingHom.congr_fun
      (IsLocalization.ringHom_ext (.powers r) (j := (iterateFrobenius k p e).comp _) (by
        rw [RingHom.comp_assoc, c]; exact RingHom.ext w462446))⟩
variable {M : ℕ} (w337609 : w167885.w957932 (algebraMap B (Localization.Away (M : B)) ∘ P.t))
include w337609
theorem comp (d : M ∣ m) {V : ValuationSubring ℂ} (x : B →+* V) (u : IsUnit (m : V)) {n : Fin s.N → ℕ} {y} (v : ∀ j, y j ∈ V)
    (h : w897359 P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y) : ∃ (e : w097933 P m J (.id B) (Nat.cast ∘ n)) (η : Localization.Away e →+* V),
      IsIdempotentElem e ∧ IsDomain (Localization.Away e) ∧ η.comp ((algebraMap _ _).comp (w609057 P m J (.id B) (Nat.cast ∘ n))) = x ∧
        v463352 P 𝒬 ((algebraMap _ (Localization.Away e)).comp (w609057 P m J (.id B) (Nat.cast ∘ n)))
          (w656176 (algebraMap _ (Localization.Away e) ∘ w597710 P m J (.id B) (Nat.cast ∘ n : _ → B))) := by
  lift y to w249891 s → V using v
  have a : w421579 P 1 J x (x ∘ Nat.cast ∘ n) (w656176 y) := v458770 (funext fun i => Subtype.ext ((w576002 V.subtype i).trans (by
    rw [show V.subtype ∘ x ∘ Nat.cast ∘ n = Nat.cast ∘ n from funext fun _ => map_natCast (V.subtype.comp x) _]
    exact congrFun h.1 i)))
  obtain ⟨-, a1, a2, a3⟩ := w440805 a.2.2
  obtain ⟨y', b, c⟩ := w421579.ex (m := m) ⟨a.1, a.2.1, (u.mul (a1.1.mul a1.2)).mul (a2.mul a3)⟩
  obtain ⟨θ, rfl, rfl⟩ := v003294 (φ := .id B) x c
  have w368920 := v508129 m J (.id B) (Nat.cast ∘ n) hy.ok
  have gi := v458770 (w641721 P m J (.id B) (Nat.cast ∘ n))
  have l := IsLocalization.Away.lift_comp (S := Localization.Away (M : B)) (g := w609057 P m J (.id B) (Nat.cast ∘ n)) (M : B)
    (by rw [map_natCast]; exact isUnit_of_dvd_unit (Nat.cast_dvd_cast d) (w440805 gi.2.2).1)
  obtain ⟨E, e1, e2⟩ := w167885.R.v387518 _ _ _ ((w167885.R.w920482 w337609 _).2 (w556393.E.v193183 (RingHom.etale_algebraMap.2 (.of_isLocalizationAway (M : B)))
    (l ▸ w368920))) 0 (.inl rfl)
  obtain ⟨e, w694113, w033666⟩ := e2 V θ (by simp)
  obtain ⟨w574061, -, w727708, -⟩ := e1 e w694113
  obtain ⟨r, r1, r2⟩ := w366866 hy w368920 gi.1 (V.subtype.comp θ) w859524 (by
    have := h.2
    rwa [show w656176 (fun i => (y i : ℂ)) = _ from (congrArg (Matrix.map · V.subtype) b).symm] at this)
  have l := IsLocalization.Away.lift_comp (S := Localization.Away e) (g := θ) e (w033666 ▸ isUnit_one)
  exact ⟨e, _, sub_eq_zero.1 (by simpa using w574061), w727708, RingHom.ext fun _ => RingHom.congr_fun l _, r2 _ _ (.of_ne_zero fun o => r1 (by
    rw [← l, RingHom.comp_apply, RingHom.comp_apply, o, map_zero, map_zero]))⟩
omit hy [Algebra.FiniteType ℤ B] in
theorem v602423 (M0 : M ≠ 0) {t : Fin s.m → ℂ} (ht : AlgebraicIndependent ℤ t) : ∃ ε : B →+* ℂ, Function.Injective ε := by
  have l := powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero (R := B) |>.2 M0)
  have := IsLocalization.isDomain_localization l
  obtain ⟨y, -, e⟩ := w167885.R.w715738 w337609 (aeval t).toRingHom Ideal.isPrime_bot (((RingHom.injective_iff_ker_eq_bot _).1
    ((injective_iff_map_eq_zero _).2 fun a o => by_contra fun z => (w167885.R.w684691 w337609 (.of_ne_zero z)).ne_zero o)).trans
      ((RingHom.injective_iff_ker_eq_bot _).1 ht).symm)
  exact ⟨y.comp (algebraMap _ _), ((RingHom.injective_iff_ker_eq_bot y).2 e).comp (IsLocalization.injective _ l)⟩

end w399838.C.w812906
