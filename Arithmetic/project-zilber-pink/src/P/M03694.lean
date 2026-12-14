import P.M17719
import P.M09199
import P.M70006
import P.M63792
import P.M24816
import P.M82393
import P.M82651
import P.M10160
import P.M54998
import P.M51786
import P.M29623
import P.M91952
import P.M84747

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w243304.w175992
open Matrix w581521.L w581521.w397618 w581521.w397618.w534253
open w581521.LT.A (B w532108 v930430 w977481 w045670 w099627 w856003 w721392 w021289)
open w581521.w933418.w959494 (w121806 w783293 w267521 w039537)
open w581521.w234091 (w892880 w277309 w680328 w143237 w404253 w106430 w776185 w494702 Pair w287700 w283160 v780494 w608540)
open w581521.w234091.v747052 (w418333 w762510)
open w581521.w933418 (v921748 w940399 Eqv w932892 v261831 w014786 w524132 v083616)
open w581521.Top.U (w172034)

variable {n m N p : ℕ} {L : w148367 n}
section
variable {P : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, v921748 p → Prop}
theorem w736680 (h : w274932 P) : w119390 fun p v => P p v.V := h.imp fun _ a => ⟨a.1, fun p b c V d _ => a.2 p b c V d⟩
theorem w423463 (h : w119390 R) (k : ∀ p v, p.Prime → R p v → R' p v) : w119390 R' :=
  h.imp fun _ a => ⟨a.1, fun p b c V d l => k p _ b (a.2 p b c V d l)⟩
theorem w675419 (h : w119390 R) (k : w119390 R') : w119390 fun p v => R p v ∧ R' p v := let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l t => ⟨b p i (mt (·.mul_right N) j) V l t, d p i (mt (·.mul_left M) j) V l t⟩⟩
theorem w376479 {ι : Type} [Finite ι] {R : ι → ∀ p, v921748 p → Prop} (h : ∀ i, w119390 (R i)) : w119390 fun p v => ∀ i, R i p v := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l t i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l t⟩
theorem w330143 (h : 0 < N) : w119390 fun p _ => N.Coprime p := ⟨N, h, fun _ a b _ _ _ => ((Nat.Prime.coprime_iff_not_dvd a).2 b).symm⟩
theorem w458324 {v : v921748 p} (hp : p.Prime) (h : N.Coprime p) : v.V.valuation N = 1 :=
  w810138.w527224.w456837.w867645 v.V v.lt hp ((Nat.Prime.coprime_iff_not_dvd hp).1 h.symm)
theorem w288929 {c : ℂ} (h : IsAlgebraic ℚ c) : w119390 fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine w423463 (w330143 (Int.natAbs_pos.2 d0)) fun p v a b => ?_
  have := (v.V.valuation_le_one_iff _).2 (w810138.w557246.w566179 v.V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, w458324 a b, one_mul,
    v.V.valuation_le_one_iff] at this
theorem w748473 {ι : Type} [Finite ι] {R : ι → ∀ p, v921748 p → Prop} (h : ∀ i, v783488 (R i)) (k : w119390 R') {Q : ∀ p, v921748 p → Prop}
    (q : ∀ p v, p.Prime → (∀ i, R i p v) → R' p v → Q p v) : v783488 Q := by
  choose K f a using h
  exact ⟨⨆ i, K i, inferInstance, w423463 (w675419 (w376479 a) k) fun p v b c s =>
    q p v b (fun i => c.1 i fun x t => s x (le_iSup K i t)) c.2⟩
end
theorem w728465 (A B : w427199 n ℚ) : v083616 (A * B) = v083616 A * v083616 B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem w642257 (A B : w427199 n ℚ) : v083616 (A - B) = v083616 A - v083616 B := map_sub (Rat.castHom ℂ).mapMatrix A B
theorem w501138 : v083616 (1 : w427199 n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem w838845 (O : Subring ℂ) (i j : Fin n) : (1 : w427199 n ℂ) i j ∈ O := by by_cases q : i = j <;> simp [one_apply, q]
def w564480 (D : w063846) (x : w295602 D.n ℂ) : Prop := ∀ y ∈ D.X, D.w046811 y *ᵥ x = 0
theorem w645499 {y : w295602 n ℂ} (h : ad L ℂ y ^ 3 = -ad L ℂ y) {a b : ℂ} (e : a ^ 2 + b ^ 2 = 2 * b) :
    w954675 L (1 + a • ad L ℂ y + b • ad L ℂ y ^ 2) := fun x => by
  have g1 := w115076 h x
  have g2 := w842954 h x
  simp only [add_mulVec, one_mulVec, smul_mulVec, pow_two, pow_three, ← mulVec_mulVec, w512220, w758509, w343292, mul_assoc] at h g1 g2 ⊢
  generalize ad L ℂ y = A at *
  generalize ad L ℂ x = X at *
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, h, g1, g2, mul_neg]
  match_scalars <;> first | ring1 | linear_combination e | linear_combination -e

theorem w237499 (U : w508236 n) : ∃ P : w427199 n ℤ, ∀ x, w277309 P *ᵥ x ∈ U ∧ (x ∈ U → w277309 P *ᵥ x = x) := by
  let f : w295602 n ℤ →ₗ[ℤ] w295602 n ℚ ⧸ U := U.mkQ.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℚ).compLeft (Fin n)
  have k : ∀ a, f.rangeRestrict a = 0 ↔ w684624 a ∈ U := fun a => Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero U)
  have : IsAddTorsionFree (w295602 n ℚ ⧸ U) := .of_isTorsionFree ℚ _
  obtain ⟨s, e⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  refine ⟨LinearMap.toMatrix' (.id - s ∘ₗ f.rangeRestrict), fun x => ?_⟩
  obtain ⟨d, a, -, d0, q, -⟩ := w404253 x x
  have d1 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  rw [← U.smul_mem_iff d1, ← U.smul_mem_iff (x := x) d1, ← w234091.v745273 d0, ← mulVec_smul, ← q, ← w680328, ← k, ← k,
    LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  exact ⟨sub_eq_zero.2 (LinearMap.congr_fun e _).symm, fun z => by rw [z, map_zero, sub_zero]; rfl⟩

structure w885902 where
  O : Subring ℂ
  I : AddSubgroup ℂ
  mul : ∀ a ∈ O, ∀ b ∈ I, a * b ∈ I
  le : ∀ a ∈ I, a ∈ O
def w835813 (O : Subring ℂ) (π : ℕ) : w885902 := ⟨O, O.toAddSubgroup.map (AddMonoidHom.mulLeft (π : ℂ)),
  by rintro a u _ ⟨w, v, rfl⟩; exact ⟨a * w, O.mul_mem u v, mul_left_comm _ _ _⟩, by rintro _ ⟨w, v, rfl⟩; exact mul_mem (natCast_mem O π) v⟩
def w382937 (V : ValuationSubring ℂ) : w885902 := ⟨V.toSubring, ⟨⟨⟨{a | V.valuation a < 1}, fun u v => V.valuation.map_add_lt u v⟩, by simp⟩,
  fun u => by simpa using u⟩, fun a u b v => (map_mul V.valuation a b).trans_lt
    ((mul_le_of_le_one_left' ((V.valuation_le_one_iff a).2 u)).trans_lt v), fun a u => (V.valuation_le_one_iff a).1 (le_of_lt u)⟩
def v116123 (p : ℕ) : Subring ℂ where
  carrier := {a | ∃ (k : ℕ) (z : ℤ), (p : ℂ) ^ k * a = z}
  mul_mem' := fun ⟨k, z, e⟩ ⟨l, w, f⟩ => ⟨k + l, z * w, by rw [Int.cast_mul, ← e, ← f]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := fun ⟨k, z, e⟩ ⟨l, w, f⟩ => ⟨k + l, p ^ l * z + p ^ k * w, by push_cast; rw [← e, ← f]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := fun ⟨k, z, e⟩ => ⟨k, -z, by rw [Int.cast_neg, ← e, mul_neg]⟩
theorem w470265 (p0 : p ≠ 0) {α β : w427199 n ℚ} : Eqv p N α β ↔ ∀ i j, (v083616 α - v083616 β) i j ∈ (w835813 (v116123 p) N).I := by
  have p1 : ∀ k : ℕ, (p : ℂ) ^ k ≠ 0 := fun k => pow_ne_zero k (Nat.cast_ne_zero.2 p0)
  refine ⟨fun ⟨k, A, e⟩ i j => ⟨A i j / p ^ k, ⟨k, _, mul_div_cancel₀ _ (p1 k)⟩, ?_⟩, fun h => ?_⟩
  · show (N : ℂ) * _ = _
    rw [← mul_div_assoc, div_eq_iff (p1 k), mul_comm _ (_ ^ k)]
    simpa using (congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)).symm
  have : ∀ i j, ∃ (k : ℕ) (z : ℤ), (p : ℂ) ^ k * (v083616 α - v083616 β) i j = N * z := fun i j =>
    let ⟨w, ⟨k, z, e⟩, f⟩ := h i j; ⟨k, z, by rw [← f, ← e]; exact mul_left_comm _ _ _⟩
  choose k z e using this
  obtain ⟨K, b⟩ := (Set.finite_range fun x : Fin n × Fin n => k x.1 x.2).bddAbove
  refine ⟨K, of fun i j => p ^ (K - k i j) * z i j, Matrix.ext fun i j => Rat.cast_injective (α := ℂ) ?_⟩
  have := congrArg ((p : ℂ) ^ (K - k i j) * ·) (e i j)
  simp only [← mul_assoc, ← pow_add, Nat.sub_add_cancel (b ⟨(i, j), rfl⟩)] at this
  simpa [mul_assoc, mul_left_comm] using this
theorem w828538 {k : ℕ} (A : w892880 m n ℤ) (A' : w892880 n k ℤ) : w977481 (A * A') = w977481 A * w977481 A' := Matrix.map_mul (f := Int.castRingHom ℂ)
theorem w634649 (A : w427199 n ℤ) : v083616 (w277309 A) = w977481 A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w837436 (A : w892880 m n ℤ) {x : w295602 n ℤ} {z : ℤ} (h : ∀ i, z ∣ x i) (i) : z ∣ (A *ᵥ x) i :=
  show z ∣ ∑ j, A i j * x j from Finset.dvd_sum fun j _ => (h j).mul_left _
theorem w382967 {φ : w892880 n m ℤ} {δ : w427199 n ℚ} {δ₁ : w427199 m ℚ} (e : δ * w277309 φ = w277309 φ * δ₁) : v083616 δ * w977481 φ = w977481 φ * v083616 δ₁ := by
  rw [← show Top.U.w246276 ℂ (w277309 φ) = w977481 φ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact (Top.U.w675402 δ _).symm.trans ((congrArg (Top.U.w246276 ℂ) e).trans (Top.U.w675402 _ δ₁))
theorem w896538 (k : ℤ) (a : w295602 n ℤ) : w684624 (k • a) = (k : ℚ) • w684624 a := funext fun _ => Int.cast_mul _ _
def v609327 (W : Submodule ℤ (w295602 n ℤ)) : w508236 n where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ ∃ a ∈ W, w684624 a = (d : ℚ) • x}
  add_mem' := by
    rintro x y ⟨d, d0, a, u, e⟩ ⟨d', d1, a', u', e'⟩
    refine ⟨d * d', mul_pos d0 d1, (d' : ℤ) • a + (d : ℤ) • a', add_mem (W.smul_mem _ u) (W.smul_mem _ u'), ?_⟩
    rw [show w684624 ((d' : ℤ) • a + (d : ℤ) • a') = w684624 _ + w684624 _ from funext fun _ => Int.cast_add _ _, w896538, w896538, e, e']
    push_cast; module
  zero_mem' := ⟨1, one_pos, 0, zero_mem _, by rw [w234091.w342578, smul_zero]⟩
  smul_mem' := by
    rintro q x ⟨d, d0, a, u, e⟩
    exact ⟨d * q.den, mul_pos d0 q.den_pos, q.num • a, W.smul_mem _ u, by
      rw [w896538, e, smul_smul, smul_smul, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num, mul_comm]⟩
theorem w209680 (a : w295602 n ℤ) : w977481 (ad L ℤ a) = ad L ℂ (v930430 a) := w234091.w895498 L (Int.castRingHom ℂ) a
theorem w106930 (a : w295602 n ℤ) : LT.A.v083616 (w684624 a) = v930430 a := funext fun _ => Rat.cast_intCast _
theorem w947159 (a b : w295602 n ℤ) : w684624 (ad L ℤ a *ᵥ b) = ad L ℚ (w684624 a) *ᵥ w684624 b :=
  (w680328 _ _).trans (congrArg (· *ᵥ w684624 b) (w234091.w895498 L (Int.castRingHom ℚ) a))

namespace w885902
variable (J : w885902) {A : w892880 m n ℂ} {x : w295602 n ℂ}
theorem w215611 (a : ∀ i j, A i j ∈ J.O) (b : ∀ i, x i ∈ J.O) (i : Fin m) : (A *ᵥ x) i ∈ J.O :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => mul_mem (a i j) (b j)
theorem w354858 (a : ∀ i j, A i j ∈ J.O) (b : ∀ i, x i ∈ J.I) (i : Fin m) : (A *ᵥ x) i ∈ J.I :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => J.mul _ (a i j) _ (b j)
theorem v463679 (a : ∀ i j, A i j ∈ J.I) (b : ∀ i, x i ∈ J.O) (i : Fin m) : (A *ᵥ x) i ∈ J.I :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => mul_comm (x j) _ ▸ J.mul _ (b j) _ (a i j)
theorem w676561 (A : w892880 m n ℤ) (i j) : w977481 A i j ∈ J.O := intCast_mem _ _
theorem w206678 (b : ∀ i, x i ∈ J.O) (i j) : ad L ℂ x i j ∈ J.O := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (b k) (intCast_mem _ _)
theorem w226974 (b : ∀ i, x i ∈ J.I) (i j) : ad L ℂ x i j ∈ J.I := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => (mul_comm _ _).subst (motive := (· ∈ J.I)) (J.mul _ (intCast_mem _ (L.c k i j)) _ (b k))
variable (hN : (N : ℂ) ∈ J.I)
include hN
theorem w269440 {z : ℤ} (h : (N : ℤ) ∣ z) : (z : ℂ) ∈ J.I := by
  obtain ⟨w, rfl⟩ := h
  rw [mul_comm, Int.cast_mul, Int.cast_natCast]; exact J.mul _ (intCast_mem _ w) _ hN
theorem v694194 {A A' : w892880 m n ℤ} (h : w217210 N A A') (i j) : (w977481 A - w977481 A') i j ∈ J.I := by
  have := J.w269440 hN (h i j); rwa [Matrix.sub_apply, Int.cast_sub] at this
theorem w905925 {u : w427199 n ℤ} (h : ∀ a, w217210 N (u * ad L ℤ a) (ad L ℤ (u *ᵥ a) * u)) (b : ∀ i, x i ∈ J.O) (i j) :
    (w977481 u * ad L ℂ x - ad L ℂ (w977481 u *ᵥ x) * w977481 u) i j ∈ J.I := by
  let F := LinearMap.mulLeft ℂ (w977481 u) ∘ₗ w447472 L ℂ - LinearMap.mulRight ℂ (w977481 u) ∘ₗ w447472 L ℂ ∘ₗ (w977481 u).mulVecLin
  show F x i j ∈ _
  rw [pi_eq_sum_univ' x, map_sum, Matrix.sum_apply]
  refine sum_mem fun k _ => ?_
  have := J.v694194 hN (h (Pi.single k 1)) i j
  rw [w828538, w828538, w209680, w209680, w099627, w856003] at this
  rw [map_smul]
  exact J.mul _ (b k) _ this
end w885902

variable {D D₁ : w063846} {c : w295602 D.n ℝ} {𝔱 U : w508236 D.n}
def w767388 (c : w295602 D.n ℝ) (𝔱 : w508236 D.n) (W : Submodule ℤ (w295602 D.n ℤ)) : Prop := (∀ x ∈ W, ∀ y ∈ W, ad D.L ℤ x *ᵥ y ∈ W) ∧
  (∀ a, (∀ y ∈ D.X, w776185 D y (w684624 a)) → a ∈ W) ∧ ∀ U h x, w014786 c 𝔱 U → w684624 h ∈ 𝔱 → w684624 x ∈ U → ad D.L ℤ h *ᵥ x ∈ W
def v893965 (c : w295602 D.n ℝ) (𝔱 : w508236 D.n) (d : ℕ) : Prop := ∀ W, w767388 c 𝔱 W → ∀ i, (d : ℤ) • (Pi.single i 1 : w295602 D.n ℤ) ∈ W
theorem gen (sp : w234091.w792789) (b : w524132 D c 𝔱) : ∃ d, 0 < d ∧ v893965 c 𝔱 d := by
  let W₀ := sInf {W | w767388 c 𝔱 W}
  have g : w767388 c 𝔱 W₀ := ⟨fun x u y v => Submodule.mem_sInf.2 fun W k => k.1 x (Submodule.mem_sInf.1 u W k) y
    (Submodule.mem_sInf.1 v W k), fun a u => Submodule.mem_sInf.2 fun W k => k.2.1 a u,
      fun U h x r u v => Submodule.mem_sInf.2 fun W k => k.2.2 U h x r u v⟩
  have w : ∀ W, w767388 c 𝔱 W → W₀ ≤ W := fun W k => sInf_le k
  clear_value W₀
  let U' := v609327 W₀
  have w059037 : ∀ {d d' : ℕ} {a a' x x'}, 0 < d → 0 < d' → w684624 a = (d : ℚ) • x → w684624 a' = (d' : ℚ) • x' → ad D.L ℤ a *ᵥ a' ∈ W₀ →
      ad D.L ℚ x *ᵥ x' ∈ U' := fun d0 d1 e e' u =>
    ⟨_, mul_pos d0 d1, _, u, by rw [w947159, e, e', w758509, smul_mulVec, mulVec_smul, smul_smul, Nat.cast_mul]⟩
  obtain ⟨⟨U₀, w912599, ce, w109547⟩, -⟩ := sp D
  have t : ⊤ ≤ U' := w912599.sup_eq_top.ge.trans (sup_le ((w109547 c b.1.1).1.2 U' (fun x ⟨_, d0, a, u, e⟩ x' ⟨_, d1, a', u', e'⟩ =>
      w059037 d0 d1 e e' (g.1 a u a' u')) fun w k => by
    rw [← neg_mem_iff, ← w769347 b.1.1 k.2]
    refine Submodule.mem_comap.1 (b.2.2.trans (iSup₂_le (a := (w398963 U').comap (ad D.L ℝ c).mulVecLin) fun U r x u =>
      w359305 (fun h s x s' => w663332 ?_) c b.1.2.2 x u) (LinearMap.mem_range_self _ w) :)
    obtain ⟨d, a, a', d0, e, e'⟩ := w404253 h x
    exact w059037 d0 d0 e e' (g.2.2 U a a' r (e ▸ 𝔱.smul_mem _ s) (e' ▸ U.smul_mem _ s'))) fun x u =>
      let ⟨d, a, _, d0, e, _⟩ := w404253 x x; ⟨d, d0, a, g.2.1 a ((ce _).1 (e ▸ Submodule.smul_mem _ _ u)), e⟩)
  choose d d0 a u e using fun i => t (x := w684624 (Pi.single i 1)) trivial
  refine ⟨∏ i, d i, Finset.prod_pos fun i _ => d0 i, fun W k i => ?_⟩
  obtain ⟨r, q⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [q, mul_comm, Nat.cast_mul, mul_smul, ← w143237 ((e i).trans (w896538 (d i) _).symm)]
  exact W.smul_mem _ (w W k (u i))

section
variable (b : w524132 D c 𝔱) (s : ∀ a ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U)
include b s
theorem v989340 {W : Submodule ℂ (w295602 D.n ℂ)} (h0 : v015092 𝔱 ≤ W) (h1 : ∀ x ∈ v015092 U, x ≠ 0 →
    (∀ f : w427199 D.n ℂ, (∀ t ∈ v015092 𝔱, f * ad D.L ℂ t = ad D.L ℂ t * f) → ∃ r : ℂ, r • x = f *ᵥ x) → x ∈ W) : v015092 U ≤ W := fun y u => by
  obtain ⟨I, _, β, χ, e, k⟩ := w830886.w821038 b.1 b.2.1
  refine LT.v049065 β fun j d => (k j).elim (@h0 _) fun z => h1 _ (w830886.v918387 β (fun i f => (z i f).elim fun t g => ⟨_, _, e t, g,
    fun _ => w267521 (fun r r' w w' => w721392 (L := D.L) r w ▸ w783293.2 (s r r' w w')) t.2⟩) u d) (β.ne_zero j) fun f cm => ?_
  exact Submodule.mem_span_singleton.1 (LT.v049065 β fun i q => by_contra fun o =>
    (z i fun w => o (w ▸ Submodule.mem_span_singleton_self _)).elim fun t g => g (w830886.w210605 β (e t) (by
      rw [w532108, mulVec_mulVec, ← cm _ t.2, ← mulVec_mulVec, ← w532108, e, mulVec_smul]) q).symm)
theorem v959090 {f : w427199 D.n ℂ} (cm : ∀ t ∈ v015092 𝔱, f * ad D.L ℂ t = ad D.L ℂ t * f) (z : ∀ t ∈ v015092 𝔱, f *ᵥ t = 0) :
    ∀ x ∈ v015092 U, f *ᵥ x ∈ v015092 U :=
  v989340 b s (W := (v015092 U).comap f.mulVecLin) (fun t u => (z t u).symm.subst (motive := (· ∈ v015092 U)) (zero_mem _)) fun _ u _ h =>
    let ⟨r, e⟩ := h f cm; e.subst (motive := (· ∈ v015092 U)) (Submodule.smul_mem _ r u)
variable {α : w427199 D.n ℚ} (h : w954675 D.L α) (f : ∀ a ∈ 𝔱, α *ᵥ a = a)
include h f
omit b s in
theorem w828527 : ∀ t ∈ v015092 𝔱, (v083616 α - 1) *ᵥ t = 0 ∧ (v083616 α - 1) * ad D.L ℂ t = ad D.L ℂ t * (v083616 α - 1) := fun t u => by
  have e : v083616 α *ᵥ t = t := w121806 (V := LinearMap.eqLocus (v083616 α).mulVecLin .id).2 (fun a o => (w172034 α a).trans (congrArg _ (f a o))) u
  have : v083616 α * _ = ad D.L ℂ (v083616 α *ᵥ t) * v083616 α := Top.U.w949582.v508012 ℂ h t
  rw [sub_mulVec, e, one_mulVec, sub_self, sub_mul, mul_sub, this, e, one_mul, mul_one]
  exact ⟨rfl, rfl⟩
theorem w374330 {x} (u : x ∈ U) : α *ᵥ x ∈ U := by
  have := add_mem (v959090 b s (fun t u => (w828527 h f t u).2) (fun t u => (w828527 h f t u).1) _ (w783293.2 u)) (w783293.2 u)
  rw [sub_mulVec, one_mulVec, sub_add_cancel] at this
  exact w783293.1 ((w172034 α x).subst (motive := (· ∈ v015092 U)) this)
end

theorem w046201 {v : v921748 p} (pp : p.Prime) (w042049 : Nat.Coprime 3 p) (b : w524132 D c 𝔱) {δ : w427199 D.n ℚ} (t : w568236 v c 𝔱 δ) {a} (h : w776185 D c a) :
    v083616 δ *ᵥ LT.A.v083616 a = LT.A.v083616 a := by
  obtain ⟨⟨j, -, hm, β, -, -, i, -⟩, f, ⟨k, A, e⟩, ty⟩ := t
  let H := w039537 (LinearMap.ker (B D.L (v337716 c)))
  have w883187 : v015092 H ≤ LinearMap.ker (B D.L (v337716 c)) := w121806.2 fun _ u => u
  have s : ∀ t ∈ 𝔱, ∀ x ∈ H, ad D.L ℚ t *ᵥ x ∈ H := fun t u x (w : ad D.L ℂ (v337716 c) *ᵥ LT.A.v083616 x = 0) => by
    show B D.L (v337716 c) (LT.A.v083616 _) = 0
    rw [w721392, w532108, w532108, v511422, w, show ad D.L ℂ (v337716 c) *ᵥ LT.A.v083616 t = 0 from w830886.w261691 b.2.1 (w021289.2 b.1.2.2) (w783293.2 u), w611040,
      zero_mulVec, mulVec_zero, add_zero]
  obtain ⟨P, hP⟩ := w237499 H
  have w047994 : ∀ x, v083616 (w277309 P) *ᵥ x ∈ v015092 H := LT.A.w534255 fun j => by
    rw [← LT.A.w501138]; exact (w172034 (w277309 P) _).symm.subst (motive := (· ∈ v015092 H)) (w783293.2 (hP _).1)
  have w260135 : ∀ x ∈ v015092 H, v083616 (w277309 P) *ᵥ x = x := w121806 (V := LinearMap.eqLocus (v083616 (w277309 P)).mulVecLin .id).2 fun a o =>
    (w172034 _ a).trans (congrArg _ ((hP a).2 o))
  have q : ∀ x, v083616 ((3 : ℚ)⁻¹ • ((δ - 1) * w277309 P)) *ᵥ x = (3 : ℂ)⁻¹ • ((v083616 δ - 1) *ᵥ v083616 (w277309 P) *ᵥ x) := fun x => by
    rw [mulVec_mulVec, ← smul_mulVec, ← w501138, ← w642257, ← w728465]
    exact congrArg (· *ᵥ x) (Matrix.ext fun i j => by simp)
  have F := w828527 hm.1 f
  have z := @w830886.small D ((3 : ℚ)⁻¹ • ((δ - 1) * w277309 P)) p (w810138.F.w774639 w810138.F.w094303) v pp k (A * P) (by
    rw [smul_comm, ← smul_mul_assoc, e, smul_mul_assoc, smul_smul]; simpa using w418333 A P) fun r ⟨x, x0, w⟩ => by
    obtain rfl | w575353 := eq_or_ne r 0
    · simp
    rw [q] at w
    have u : x ∈ v015092 H := (Submodule.smul_mem_iff _ w575353).1 (w ▸ Submodule.smul_mem _ _
      (v959090 b s (fun t u => (F t u).2) (fun t u => (F t u).1) _ (w047994 x)))
    rw [w260135 x u, inv_smul_eq_iff₀ three_ne_zero, sub_mulVec, one_mulVec, sub_eq_iff_eq_add, smul_smul] at w
    replace w : v083616 δ *ᵥ x = (3 * r + 1) • x := by rw [w, add_smul, one_smul]
    have n1 := w830886.v791575 (s := 0) b.1.1 hm.1 i x0 w ((w883187 u).trans (zero_smul _ _).symm)
    have w570428 := ty x 0 _ x0 (by rw [w758509, smul_mulVec, show ad D.L ℂ (v337716 c) *ᵥ x = 0 from w883187 u]; simp) w
    have w074350 := norm_sub_le (3 * r + 1) 1
    rw [add_sub_cancel_right, n1, norm_mul, norm_one, Complex.norm_ofNat] at w074350
    have w809400 := (v.V.valuation_le_one_iff _).2 (sub_mem ((v.V.valuation_le_one_iff _).1 (w570428.trans (zpow_zero _)).le) (one_mem _))
    rw [add_sub_cancel_right, map_mul, show v.V.valuation 3 = 1 from w458324 pp w042049, one_mul] at w809400
    exact ⟨(v.V.valuation_le_one_iff _).1 w809400, by linarith⟩
  have := v989340 b s (W := LinearMap.ker (v083616 δ - 1).mulVecLin) (fun t u => (F t u).1) (fun x u x0 k => by
    obtain ⟨r, w⟩ := k _ fun t u => (F t u).2
    have := z (b := 3⁻¹ * r) ⟨x, x0, by rw [q, w260135 x u, ← w, smul_smul]⟩
    exact w.symm.trans (by rw [(mul_eq_zero.1 this).resolve_left (by norm_num), zero_smul]))
      (w783293 (u := a).2 ((LT.A.w442634 c (w729349 a)).symm.trans ((congrArg v337716 h).trans (funext fun _ => Complex.ofReal_zero))))
  rwa [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at this

def w823596 (D : w063846) (E : w427199 D.n ℂ) : Prop := E * E = E ∧ ∀ x, E * ad D.L ℂ x = ad D.L ℂ (E *ᵥ x) ∧ ad D.L ℂ x * E = ad D.L ℂ (E *ᵥ x)
theorem w314679 (D : w063846) : ∃ E, w823596 D E ∧ (∀ x, w564480 D x ↔ E *ᵥ x = x) ∧ w119390 fun _ v => ∀ i j, E i j ∈ v.V := by
  obtain ⟨e, w140793, al, -⟩ := w240050.w620167.f670928 w240050.w114941.w305471 D
  obtain ⟨sq, w986238, -⟩ := w240050.w620167.w720830 D e w140793
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have w382967 : ∀ y, r e *ᵥ v337716 y = v337716 (e *ᵥ y) := fun y => (w801708 e y).symm
  replace w986238 : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := w986238
  refine ⟨1 - r e, ⟨by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun x => by
    rw [sub_mul, mul_sub, sub_mulVec, w550753, (w986238 x).1, (w986238 x).2, one_mul, mul_one, one_mulVec]; exact ⟨rfl, rfl⟩⟩, fun x => ?_,
    w423463 (w376479 fun i => w376479 fun j => w288929 ((al i j).algHom (Complex.ofRealAm.restrictScalars ℚ))) fun p v _ h i j =>
      sub_mem (w838845 v.V.toSubring i j) (h i j)⟩
  rw [sub_mulVec, one_mulVec, sub_eq_self]
  refine ⟨fun h => w128633 D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
    rw [w063846.w046811, ← w140793.1 y t, ← w382967, ← (w986238 _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
  rw [← (w986238 x).2, ← mulVec_mulVec, show (Pi.single i 1 : w295602 D.n ℂ) = v337716 (Pi.single i 1) from
    funext fun s => by by_cases q : s = i <;> simp [v337716, q], w382967, zero_mulVec]
  exact Submodule.span_le (p := LinearMap.ker (((B D.L x).restrictScalars ℝ) ∘ₗ (Algebra.linearMap ℝ ℂ).compLeft (Fin D.n))).2
    (fun y t => (w605519 _ _).trans (neg_eq_zero.2 (h y t))) (w140793.2 _).1

theorem v537254 (J : w885902) (b : w524132 D c 𝔱) {d : ℕ} (G : v893965 c 𝔱 d) {u : w427199 D.n ℤ} (hN : (N : ℂ) ∈ J.I)
    (wf : ∀ a, w217210 N (u * ad D.L ℤ a) (ad D.L ℤ (u *ᵥ a) * u) ∧ ((∀ y ∈ D.X, w776185 D y (w684624 a)) → ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i))
    {g E : w427199 D.n ℂ} (hg : w954675 D.L g) (ce : w823596 D E) (w430807 : ∀ i j, E i j ∈ J.O)
    (fx : ∀ a, (∀ y ∈ D.X, w776185 D y (w684624 a)) → E *ᵥ v930430 a = v930430 a ∧ g *ᵥ v930430 a = v930430 a)
    (w384715 : ∀ U, w014786 c 𝔱 U → ∀ x ∈ v015092 U, (∀ i, x i ∈ J.O) → E *ᵥ x = x → ∀ i, ((g - w977481 u) *ᵥ x) i ∈ J.I) (i j) :
    d * ((g - w977481 u) * E) i j ∈ J.I := by
  let W : Submodule ℤ (w295602 D.n ℤ) := (Submodule.pi .univ fun _ => AddSubgroup.toIntSubmodule J.I).comap
    (((g - w977481 u) * E).mulVecLin.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℂ).compLeft _)
  have w : ∀ a, a ∈ W ↔ ∀ i, ((g - w977481 u) *ᵥ E *ᵥ v930430 a) i ∈ J.I := fun a => by
    rw [mulVec_mulVec]; exact ⟨fun h i => h i trivial, fun h i _ => h i⟩
  have o : ∀ a i, (E *ᵥ v930430 a) i ∈ J.O := fun a => J.w215611 w430807 fun _ => intCast_mem _ _
  have hE : w954675 D.L E := fun x => by rw [← (ce.2 x).2, mul_assoc, ce.1, (ce.2 x).1, (ce.2 x).2]
  have := (w _).1 (G W ⟨fun x r y s => (w _).2 fun i => ?_, fun a r => (w _).2 fun i => ?_, fun U h x r s t => (w _).2
    (w384715 U r _ ?_ (o _) (by rw [mulVec_mulVec, ce.1]))⟩ j) i
  · rwa [show v930430 ((d : ℤ) • Pi.single j 1) = (d : ℂ) • v930430 (Pi.single j 1) from funext fun _ => by simp [v930430], w856003, mulVec_mulVec,
      mulVec_smul, mulVec_single_one] at this
  · rw [w] at r s
    have w148394 := o x
    have w981868 := o y
    rw [w045670, w532108, hE.w059037]
    generalize E *ᵥ v930430 x = X at *
    generalize E *ᵥ v930430 y = Y at *
    have gy : ∀ i, (g *ᵥ Y) i ∈ J.O := fun i => by
      simpa [sub_mulVec] using add_mem (J.le _ (s i)) (J.w215611 (J.w676561 u) w981868 i)
    rw [show (g - w977481 u) *ᵥ ad D.L ℂ X *ᵥ Y = ad D.L ℂ ((g - w977481 u) *ᵥ X) *ᵥ g *ᵥ Y + ad D.L ℂ (w977481 u *ᵥ X) *ᵥ (g - w977481 u) *ᵥ Y -
      (w977481 u * ad D.L ℂ X - ad D.L ℂ (w977481 u *ᵥ X) * w977481 u) *ᵥ Y by
        simp only [sub_mulVec, hg.w059037, w550753, mulVec_sub, ← mulVec_mulVec]; abel]
    exact sub_mem (add_mem (J.v463679 (J.w226974 r) gy i) (J.w354858 (J.w206678 (J.w215611 (J.w676561 u) w148394)) s i)) (J.v463679 (J.w905925 hN (fun a => (wf a).1) w148394) w981868 i)
  · rw [(fx a r).1, sub_mulVec, (fx a r).2, ← w099627]
    simpa [v930430] using neg_mem (J.w269440 hN ((wf a).2 r i))
  · have k := w106930 h ▸ w783293.2 s
    rw [w045670, w532108, mulVec_mulVec]
    exact v959090 b r.2.1 (fun t q => by
      have := (w343292 (L := D.L) (v930430 h) t).symm
      rw [show ad D.L ℂ (v930430 h) *ᵥ t = 0 from w830886.w261691 b.2.1 k q, w611040, sub_eq_zero] at this
      rw [mul_assoc, this, ← mul_assoc, (ce.2 t).1, ← (ce.2 t).2, mul_assoc]) (fun t q => by
      rw [← mulVec_mulVec, show ad D.L ℂ (v930430 h) *ᵥ t = 0 from w830886.w261691 b.2.1 k q, mulVec_zero]) _ (w106930 x ▸ w783293.2 t)

theorem v473848 (w924829 : F.w311857) (w130284 : w234091.w825489) {T₁ : w494702 D₁} {T : w494702 D} (p : Pair T₁ T) {U : w508236 D₁.n} {α : w892880 D.n D₁.n ℚ} {y₁ y σ u u₁}
    (w072722 : w287700 D₁ D U α y₁ y) (m₁ : T₁.w180751 σ y₁ y₁ u₁) (m : T.w180751 σ y y u) (hN : 0 < N) {a A} (h : w684624 a ∈ U) (q : w684624 A = α *ᵥ w684624 a) :
    ∃ b A', w684624 b ∈ U ∧ w684624 A' = α *ᵥ w684624 b ∧ (∀ i, (N : ℤ) ∣ (u₁ N *ᵥ a - b) i) ∧ ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i := by
  obtain ⟨E, e, P, w855738, w530770, co⟩ := p
  obtain ⟨G, w779923⟩ := (w234091.w544874.w159225 D₁ D E e w855738).1 U α
  obtain ⟨b, w747348, w583709⟩ := w234091.w566471.w299835 w234091.w207706 w924829 w234091.v674970 w234091.k w130284 co ((w530770 σ _ _ fun N => w283160 e (u₁ N) (u N)).2
    ⟨_, _, _, _, _, _, m₁, m, rfl, rfl, fun _ _ => w608540⟩) ((((w234091.w544874.w159225 D₁ D E e w855738).2.2 _ _ G w779923).2.2 _ _).2 w072722) N hN (v780494 e a A)
    ((w779923 _).2 ⟨w684624 a, h, by rw [← q]; exact funext fun i => by obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [v780494, w684624]⟩)
  obtain ⟨x, w766109, hx⟩ := (w779923 _).1 w747348
  obtain rfl : w684624 (fun i => b (e (.inl i))) = x := funext fun i => (congrFun hx _).trans (by simp [v780494])
  exact ⟨_, fun i => b (e (.inr i)), w766109, funext fun i => (congrFun hx _).trans (by simp [v780494]),
    fun i => by simpa [w234091.w283160, v780494, mulVec, dotProduct, ← e.sum_comp] using w583709 (e (.inl i)),
    fun i => by simpa [w234091.w283160, v780494, mulVec, dotProduct, ← e.sum_comp] using w583709 (e (.inr i))⟩
theorem w036532 {α : w892880 D.n D₁.n ℚ} {z} (l : Top.w925012 D₁ D α z) (y) : ad D.L ℝ (w343542 α *ᵥ y + z) * w343542 α = w343542 α * ad D₁.L ℝ y := by
  rw [w512220, Matrix.add_mul, l.w481399.1, add_zero]; exact (Top.U.w949582.v508012 ℝ l.lie y).symm
theorem w535553 {α : w892880 D.n D₁.n ℚ} {z y} {U : w508236 D₁.n} (l : Top.w925012 D₁ D α z) (t : D₁.v970510 U y) : w287700 D₁ D U α y (w343542 α *ᵥ y + z) :=
  ⟨t, l.mem y t.1.1, fun x _ => ⟨fun x' _ => by rw [mulVec_mulVec, l.lie, mulVec_mulVec],
    by rw [← w506176, mulVec_mulVec, w036532 l, mulVec_mulVec]⟩⟩

end w581521.w243304.w175992
