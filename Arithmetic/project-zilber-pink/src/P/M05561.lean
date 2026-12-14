import P.M45329
import P.M03641
import P.M30728
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
variable {i j : Fin n} {m : ℤ} {ν μ ρ : Fin l → ℤ} {Λ Λ' : v574918 l} {Ψ : Set (Fin l → ℤ)} {g g' u : w427199 n R}

def v676901 (w : w189449 l) : w707904 l := w.toAddMonoidHom.toIntLinearMap
variable (H R Λ) in
def w219913 : Submonoid (w427199 n R) where
  carrier := {g | g ∈ G H Λ ⊤ ∧ ∃ w, v174850 H w g ∧ v676901 w ∈ w104045 H Λ}
  one_mem' := ⟨one_mem _, _, v011509.w115973 (one_mem (T H ⊤)), one_mem (w104045 H Λ)⟩
  mul_mem' := fun ⟨a, _, b, c⟩ ⟨d, _, e, f⟩ => ⟨mul_mem a d, _, b.mul e, mul_mem c f⟩
theorem w953656 : T H ⊤ ≤ w219913 H R Λ := fun _ h => ⟨w202949 h, _, v011509.w115973 h, one_mem (w104045 H Λ)⟩
theorem w894972 (c : w129986 H i j m ν) (h : H.wt i ∈ Λ) (a b : R) : x H i a * x H j b * x H i a ∈ G H Λ ⊤ :=
  mul_mem (mul_mem (w808477 c.v579514 h trivial) (w808477 c.v314753 (c.v480196 ▸ neg_mem h) trivial)) (w808477 c.v579514 h trivial)
theorem w753623.w413819 (γ : w753623 H R) {ω} (h : ω ∈ w104045 H Λ) : ∃ s ∈ G H Λ (⊤ : Subring R), ∃ w, v174850 H w s ∧ v676901 w = ω := by
  induction h using Submonoid.closure_induction with
  | one => exact ⟨1, one_mem _, _, v011509.w115973 (one_mem (T H ⊤)), rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨s, s1, w, s2, rfl⟩ := ha
    obtain ⟨t, t1, v, t2, rfl⟩ := hb
    exact ⟨_, mul_mem s1 t1, _, s2.mul t2, rfl⟩
  | mem a h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    obtain ⟨p, hp, up⟩ := γ.v229546 (γ.w255345 c)
    obtain ⟨q, hq⟩ := up.exists_right_inv
    exact ⟨_, w894972 c h q (-1), _, v011509.w349312 γ.tow161820 c hp (by rw [hq, one_mul]), rfl⟩
theorem w753623.w530282 {k : Type} [Field k] {g : w427199 n k} (γ : w753623 H k) (hμ : w682062 H Λ μ) (hν : w682062 H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ w938593 H Λ ⊤ μ, ∃ s ∈ w219913 H k Λ, ∃ u' ∈ w938593 H Λ ⊤ ν, g = u * s * u' := by
  have := v011509.v738330 γ.tow161820 γ.w739279 (Z := {z | ∃ s ∈ w219913 H k Λ, ∃ u' ∈ w938593 H Λ ⊤ ν, z = s * u'}) ?_ hμ
    ⟨1, one_mem _, 1, one_mem _, (one_mul _).symm⟩
    (by rintro t _ ⟨s, a, u, b, rfl⟩; exact ⟨_, mul_mem (w953656 (v011509.w954821 t)) a, u, b, (mul_assoc _ _ _).symm⟩) hg
  · obtain ⟨u, a, _, ⟨s, b, u', c, rfl⟩, e⟩ := this
    exact ⟨u, a, s, b, u', c, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi w456038 e a _ ⟨s, s0, u, hu, rfl⟩
  obtain ⟨s1, w, s2, -⟩ := id s0
  obtain ⟨i', c, e1, p1, p2, w042049⟩ := s2.pass γ.tow161820 s1 hi w456038
  obtain ⟨j', d, e2, w087246, w105579, w358612⟩ := s2.pass γ.tow161820 s1 (v011509.w885192 e hi) (v011509.w532924 e w456038)
  have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
  by_cases f : 0 < H.wt i' ⬝ᵥ ν
  · exact ⟨0, _, ⟨s, s0, _, mul_mem (v011509.w747137 p2 f (a := c * a) trivial) hu, rfl⟩, by rw [v757584, one_mul, ← mul_assoc, w042049, mul_assoc]⟩
  by_cases a0 : a = 0
  · exact ⟨0, _, ⟨s, s0, u, hu, rfl⟩, by rw [a0, v757584, v757584]⟩
  obtain ⟨m, η, o⟩ := γ.w739279.w255345 (v011509.w885192 e hi) ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := γ.v229546 (γ.w255345 o)
  refine ⟨(p * a)⁻¹, _, ⟨_, mul_mem (⟨w894972 o (v011509.w532924 e w456038) (-(p * a)⁻¹) a, _, v011509.w349312 γ.tow161820 o hp
    (by have := up.ne_zero; field_simp), w452039 o (v011509.w532924 e w456038)⟩ : _ ∈ w219913 H k Λ) s0, _, mul_mem (v011509.w747137 w105579
      (by have := hν i' p1 p2; rw [v011509.w964868 e']; omega) (a := d * (p * a)⁻¹) trivial) hu, rfl⟩, ?_⟩
  rw [mul_assoc _ s, ← mul_assoc s (x H j' _), ← w358612]
  simp only [← mul_assoc, γ.w843118 o.v579514, add_neg_cancel, v757584, one_mul]
  rw [mul_assoc (x H i a) (x H j _), γ.w843118 o.v579514, neg_add_cancel, v757584, mul_one]

section
variable {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R))
include h2
theorem w558780 (h : g ∈ G H Λ ⊤) : φ.mapMatrix g ∈ G H Λ ⊤ :=
  (sup_le (w935568 fun ν u _ _ => Submonoid.mem_comap.2 (w956639 φ ν u ▸ w202949 (w553200 ν trivial trivial)))
    (w185369 fun i a b c _ => Submonoid.mem_comap.2 (w124579 φ h2 i c ▸ w808477 a b trivial)) : _ ≤ (G H Λ ⊤).comap φ.mapMatrix) h
variable (s : Function.Surjective φ)
include s
theorem w752541 : U H ⊤ Ψ ≤ (U H ⊤ Ψ).map φ.mapMatrix := w185369 fun i a b c _ => by
  obtain ⟨c, rfl⟩ := s c; exact ⟨_, w676317 a b trivial, w124579 φ h2 i c⟩
omit h2 in
theorem w194135 [IsLocalHom φ] : T H ⊤ ≤ (T H ⊤).map φ.mapMatrix := w935568 fun ν u _ _ => by
  obtain ⟨a, ha⟩ := s u
  obtain ⟨v, rfl⟩ := isUnit_of_map_unit φ a (ha ▸ u.isUnit)
  exact ⟨_, w553200 ν (u := v) trivial trivial, (w956639 φ ν v).trans (congrArg _ (Units.ext ha))⟩
theorem w036939 [IsLocalHom φ] : G H Λ ⊤ ≤ (G H Λ ⊤).map φ.mapMatrix :=
  sup_le ((w194135 φ s).trans (Submonoid.monotone_map w202949)) ((w752541 φ h2 s).trans (Submonoid.monotone_map w599672))
end
theorem Std.refine (σ : Std H) (ν) : ∃ ρ, (∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0) ∧ (∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ ν) ∧
    ∀ a, 0 < H.wt a ⬝ᵥ -ρ → 0 ≤ H.wt a ⬝ᵥ -ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun a => |H.wt a ⬝ᵥ 1|
  have k : ∀ a, (H.wt a ⬝ᵥ ν < 0 → H.wt a ⬝ᵥ ((M + 1) • ν + 1) < 0) ∧ (0 < H.wt a ⬝ᵥ ν → 0 < H.wt a ⬝ᵥ ((M + 1) • ν + 1)) := fun a => by
    have := abs_le.1 (hM a)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩
  refine ⟨(M + 1) • ν + 1, fun a b c => ?_, fun a b => by have := k a; omega, fun a => by
    have := k a; rw [dotProduct_neg, dotProduct_neg]; omega⟩
  have z : H.wt a ⬝ᵥ ν = 0 := by have := k a; omega
  rw [dotProduct_add, dotProduct_smul, z, smul_zero, zero_add] at c
  exact v011509.w546576 (Λ := ⊤) σ a b trivial c
section
variable (γ : w161820 H R) (z : ∀ v ∈ Λ', v ∈ Λ ∧ v ⬝ᵥ μ = 0)
include γ z
theorem w161820.w225675 (h : g ∈ G H Λ' ⊤) (h' : g' ∈ G H Λ' ⊤) (e : g * g' = 1) (hu : u ∈ w938593 H Λ ⊤ μ) : g * u * g' ∈ w938593 H Λ ⊤ μ := by
  have k : ∀ v ∈ Λ', ∀ w ∈ v836415 Λ μ 0, v + w ∈ v836415 Λ μ 0 := fun v a w b =>
    ⟨add_mem (z v a).1 b.1, by rw [add_dotProduct, (z v a).2, zero_add]; exact b.2⟩
  refine γ.w171840.2 ⟨((γ.w484050 h).1.mul (γ.w171840.1 hu).1).mul (γ.w484050 h').1, ?_⟩
  rw [← e, ← sub_mul, ← mul_sub_one]
  exact w680974 (w680974 (γ.w484050 h).2 (γ.w171840.1 hu).2 k) (γ.w484050 h').2 fun v a w b => add_comm w v ▸ k w b v a
def w161820.w508730 : Submonoid (w427199 n R) where
  carrier := {g | ∃ u ∈ w938593 H Λ ⊤ μ, ∃ m ∈ G H Λ' ⊤, g = u * m}
  one_mem' := ⟨1, one_mem _, 1, one_mem _, (one_mul _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨u, a, m, b, rfl⟩ ⟨v, c, t, d, rfl⟩
    obtain ⟨m', m1, w066881, w894543⟩ := γ.w086024 b
    exact ⟨_, mul_mem a (γ.w225675 z b m1 w066881 c), _, mul_mem b d, by simp only [mul_assoc, ← mul_assoc m', w894543, one_mul]⟩
theorem w161820.w333524 (h : g ∈ γ.w508730 z) : ∃ m ∈ G H Λ' ⊤, ∃ u ∈ w938593 H Λ ⊤ μ, g = m * u := by
  obtain ⟨u, a, m, b, rfl⟩ := h
  obtain ⟨m', m1, w066881, w894543⟩ := γ.w086024 b
  exact ⟨m, b, _, γ.w225675 z m1 b w894543 a, by rw [← mul_assoc, ← mul_assoc, w066881, one_mul]⟩
theorem w161820.w062299 (h : g ∈ G H Λ' ⊤) : g ∈ γ.w508730 z := ⟨1, one_mem _, g, h, (one_mul _).symm⟩
theorem w161820.w438737 (z' : ∀ v ∈ Λ, v ⬝ᵥ μ = 0 → v ∈ Λ') (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ μ) : w938593 H Λ ⊤ ρ ≤ γ.w508730 z :=
  w185369 fun i a b _ _ => (r i b.2).eq_or_lt.elim (fun e => γ.w062299 z (w808477 a (z' _ b.1 e.symm) trivial))
    fun e => ⟨_, v011509.w747137 b.1 e trivial, 1, one_mem _, (mul_one _).symm⟩
end

variable (γ : w753623 H R) (δ : w112899 H R)
include γ δ
theorem w753623.v382616 {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (r : ∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0)
    (hm : w954675 H.L g) (e : g * g' = 1) (hs : g ∈ w681938 H R Λ) (hs' : g' ∈ w681938 H R Λ) (h1 : φ.mapMatrix g = 1) :
    ∃ u ∈ w938593 H Λ ⊤ (-ρ), ∃ t ∈ T H ⊤, ∃ u' ∈ w938593 H Λ ⊤ ρ, g = u * t * u' :=
  let ⟨u, a, u', b, m, c, d, f⟩ := γ.w602365 φ r hm e hs hs' h1
  ⟨u, a, m, δ.tor c.2 c.1.exists_right_inv.choose_spec f fun _ => trivial, u', b, d⟩
theorem w753623.lift {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (s : Function.Surjective φ)
    (hm : w954675 H.L g) (e : g * g' = 1) (hs : g ∈ w681938 H R Λ) (hs' : g' ∈ w681938 H R Λ) (h1 : φ.mapMatrix g ∈ G H Λ ⊤) : g ∈ G H Λ ⊤ := by
  obtain ⟨k, w456038, w475049⟩ := w036939 φ γ.two s h1
  obtain ⟨k', w303567, w824431, w353047⟩ := γ.w086024 w456038
  obtain ⟨u, a, t, b, u', c, d⟩ := γ.v382616 δ φ (fun a b => v011509.w546576 (Λ := ⊤) γ.w739279 a b trivial) (hm.mul (γ.w484050 w303567).1) (v011509.w962140 e w353047)
    (w680974 hs (γ.w484050 w303567).2 (v011509.v674825 Λ)) (w680974 (γ.w484050 w456038).2 hs' (v011509.v674825 Λ)) (by rw [map_mul, ← w475049, ← map_mul, w824431, map_one])
  rw [← mul_one g, ← w353047, ← mul_assoc, d]
  exact mul_mem (mul_mem (mul_mem (w828747 a) (w202949 b)) (w828747 c)) w456038
theorem w753623.w854405 {w} (hg : g ∈ G H Λ ⊤) (h : v174850 H w g) (hw : v676901 w ∈ w104045 H Λ') : g ∈ G H Λ' ⊤ := by
  obtain ⟨s, s1, w', s2, w624511⟩ := γ.w413819 hw
  obtain rfl : w' = w := AddEquiv.ext (LinearMap.congr_fun w624511)
  obtain ⟨t, ht, rfl⟩ := δ.v687809 (γ.map (Subring.topEquiv (R := R)).symm.toRingHom).two (w359530 le_top hg) (w359530 le_top s1) h s2
  exact mul_mem s1 (w202949 ht)
theorem w753623.w497964 [IsLocalRing R] (hg : g ∈ G H Λ ⊤) (hl : IsUnit (lead H ν g)) :
    ∃ u ∈ w938593 H Λ ⊤ (-ν), ∃ u' ∈ w938593 H Λ ⊤ ν, ∃ m ∈ G H (w095070 Λ ν) ⊤, g = u * m * u' := by
  obtain ⟨ρ, r1, r2, w080042⟩ := γ.w739279.refine ν
  have r : w682062 H Λ ρ := fun a b _ => r1 a b
  let φ := IsLocalRing.residue R
  have sj : Function.Surjective φ := IsLocalRing.residue_surjective
  have γ' := γ.map φ
  obtain ⟨u, u1, s, ⟨s1, w, s2, w624511⟩, v, v1, e⟩ := γ'.w530282 r.v480196 r (w558780 φ γ.two hg)
  have l := hl.map φ
  rw [w765631, e, w075229 (Or.inr (w679883 (γ'.w387128 (fun a _ b => r2 a b.2) v1).2).2),
    w075229 (Or.inl (w679883 (γ'.w387128 (fun a _ b => w080042 a b.2) u1).2).1)] at l
  have d : ∀ v, v010796 H ρ Λ v → 0 ≤ v ⬝ᵥ ν := by rintro _ ⟨⟨a, rfl⟩, -, b⟩; exact r2 a b
  obtain ⟨s, w886459, rfl⟩ := w036939 φ γ.two sj (γ'.w854405 (δ.map φ) s1 s2 (γ.w739279.w441427 r d w624511 (by
    rintro _ ⟨⟨b, rfl⟩, -, f⟩
    exact by_contra fun t => (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left l)).ne_zero
      (det_eq_zero_of_column_eq_zero ⟨b, r2 b f⟩ fun a => s2 a b fun q => t (a.2.trans_eq (congrArg (· ⬝ᵥ ν) q))))))
  replace u1 := w752541 φ γ.two sj u1
  replace v1 := w752541 φ γ.two sj v1
  obtain ⟨u, u1, rfl⟩ := u1
  obtain ⟨v, v1, rfl⟩ := v1
  obtain ⟨u', w780697, w991243, u4⟩ := γ.w086024 (w828747 u1)
  obtain ⟨t, t2, w823203, w748634⟩ := γ.w086024 (mul_mem (w359530 inf_le_left w886459) (w828747 v1))
  have g1 := mul_mem (mul_mem w780697 hg) t2
  obtain ⟨g', g2, w731638, -⟩ := γ.w086024 g1
  obtain ⟨a, a1, b, w747348, c, c1, f⟩ := γ.v382616 δ φ r1 (γ.w484050 g1).1 w731638 (γ.w484050 g1).2 (γ.w484050 g2).2 (by
    rw [map_mul, map_mul, e]; simp only [← map_mul]; rw [mul_assoc u, ← mul_assoc u', u4, one_mul, w823203, map_one])
  have z : ∀ v ∈ w095070 Λ ν, v ∈ Λ ∧ v ⬝ᵥ ν = 0 := fun _ a => a
  have z' : ∀ v ∈ w095070 Λ ν, v ∈ Λ ∧ v ⬝ᵥ -ν = 0 := fun v a => by simpa using z v a
  have p := γ.w438737 z (fun _ a b => ⟨a, b⟩) r2
  obtain ⟨y, w223984, m, m1, y2⟩ := γ.w438737 z' (fun _ a b => ⟨a, neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans b)⟩) w080042 (mul_mem u1 a1)
  obtain ⟨m', w066881, y', w501625, w822701⟩ := γ.w333524 z (mul_mem (mul_mem (γ.w062299 z (mul_mem m1 (w202949 w747348))) (p c1)) (mul_mem (γ.w062299 z w886459) (p v1)))
  refine ⟨y, w223984, y', w501625, m', w066881, ?_⟩
  rw [mul_assoc, ← w822701, ← mul_assoc, ← mul_assoc y, ← mul_assoc y, ← y2, mul_assoc u, mul_assoc u, ← f, mul_assoc, mul_assoc, w748634, mul_one,
    ← mul_assoc, w991243, one_mul]
omit γ δ
theorem Std.w858857 (σ : Std H) : ∃ c, 0 < c ∧ ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → w753623 H R ∧ w112899 H R :=
  let ⟨c, a, _, b⟩ := σ.w507285; let ⟨d, e⟩ := v011509.w321958 σ
  ⟨c + d, by omega, fun c' f R _ u => ⟨b c' (by omega) R u, e c' (by omega) R u⟩⟩
theorem w023916 : w710439 := fun n l H σ => by
  obtain ⟨c, c0, c1⟩ := σ.w858857
  refine ⟨c, c0, fun Λ R _ ok ν g h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  exact ⟨⟨γ.w641148 h.2 h.1.exists_right_inv.choose_spec (fun _ _ a => (a trivial).elim) fun _ _ a => (a trivial).elim,
    fun ⟨u, a, u', b, m, c, d, e⟩ => d ▸ γ.w765248 a b c.1 e⟩, fun _ => γ.w497964 δ⟩

end w581521.w476069
