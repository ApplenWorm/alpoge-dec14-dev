import P.M05054
import P.M43630

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix w581521.L w581521.w209888 w581521.E w581521.E.w344946 w581521.Top.U Module w581521.w234091 IsUltrametricDist
open w581521.E.w590302 hiding w600122 w101144
open scoped w581521.E.w590302
open W (w748115 w039537 v699051)
open w692049 (w962158)
variable {l : ℕ} [Fact l.Prime] {n m : ℕ} {L : w148367 n} {𝔥 : w579530 n ℚ_[l]} {g g' ε : w427199 n ℚ_[l]} {r : ℝ}
abbrev v508713 (n l : ℕ) [Fact l.Prime] := GL (Fin n) ℚ_[l]
theorem w733006 (h : ‖g‖ ≤ r) (a : w295602 n ℚ_[l]) : ‖g *ᵥ a‖ ≤ r * ‖a‖ :=
  have w575353 := (norm_nonneg g).trans h
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => show ‖∑ k, g i k * a k‖ ≤ _ from
    norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul ((w968726 w575353).1 h i k) (norm_le_pi_norm a k) (norm_nonneg _) w575353)
theorem w687699 : (l : ℝ) ^ (-m : ℤ) = ‖(l : ℚ_[l])‖ ^ m := by rw [Padic.norm_p, _root_.zpow_neg, zpow_natCast, inv_pow]
theorem w951036 : ‖(l : ℚ_[l])‖ ^ m ≤ 1 := pow_le_one₀ w575353.le v385814.le
theorem w881442 {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b c : E} (h : ‖a - b‖ ≤ r) (h' : ‖b - c‖ ≤ r) : ‖a - c‖ ≤ r :=
  sub_add_sub_cancel a b c ▸ (norm_add_le_max _ _).trans (max_le h h')
theorem w526161 (h : ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) : v139598 𝔥 m g := fun a u _ => ⟨_, h a u, by rw [sub_self, norm_zero]; positivity⟩
theorem w597205 (h : v139598 𝔥 m g) (d : ‖g' - g‖ ≤ ‖(l : ℚ_[l])‖ ^ m) : v139598 𝔥 m g' := fun a u v => (h a u v).imp fun _ q => ⟨q.1, w881442 (by
  rw [← sub_mulVec, w687699]; exact (w733006 d a).trans (mul_le_of_le_one_right (by positivity) v)) q.2⟩
theorem w919956 (b : ‖g‖ ≤ 1) (b' : ‖g'‖ ≤ 1) (h : v139598 𝔥 m g) (h' : v139598 𝔥 m g') : v139598 𝔥 m (g * g') := fun a u v => by
  obtain ⟨c, c1, c2⟩ := h' a u v
  have w915672 : ‖c - 0‖ ≤ 1 := w881442 (b := g' *ᵥ a) ((norm_sub_rev _ _).trans_le (c2.trans (w687699.trans_le w951036)))
    (by rw [sub_zero]; exact (w733006 b' a).trans (by rwa [one_mul]))
  obtain ⟨d, d1, d2⟩ := h c c1 (by rwa [sub_zero] at w915672)
  refine ⟨d, d1, w881442 ?_ d2⟩
  rw [← mulVec_mulVec, ← mulVec_sub]
  exact (w733006 b _).trans (by rwa [one_mul])
theorem w217714 (a : ‖g‖ ≤ 1) (b : ‖g'‖ ≤ 1) : ‖g * g'‖ ≤ 1 := (w110838 a _).trans b
variable (L l) in
def w216463 : Subgroup (v508713 n l) where
  carrier := {g | w954675 L g.1 ∧ ‖g.1‖ ≤ 1 ∧ ‖g⁻¹.1‖ ≤ 1}
  mul_mem' a b := ⟨a.1.mul b.1, w217714 a.2.1 b.2.1, w217714 b.2.2 a.2.2⟩
  one_mem' := ⟨(w265755 L).one_mem.2, v551004, v551004⟩
  inv_mem' {g} a := ⟨a.1.v308409 g.mul_inv, a.2.2, a.2.1⟩
theorem w614067 {u : v508713 n l} (k : u ∈ w216463 l L) (h : v139598 𝔥 m u.1) : v139598 𝔥 m u⁻¹.1 := by
  obtain ⟨j, w271445, d⟩ := w857491 (G := (w216463 l L).toSubmonoid.map (Units.coeHom _)) (fun _ ⟨v, w, e⟩ => e ▸ ⟨w.2.1, _, ⟨_, (w216463 l L).inv_mem w, rfl⟩,
    v.mul_inv, v.inv_mul⟩) ⟨u, k, rfl⟩ (pow_pos (w575353 (l := l)) m)
  have p : ∀ i, v139598 𝔥 m (u ^ i).1 := fun i => by
    induction i with
    | zero => exact w526161 fun a v => by rwa [pow_zero, Units.val_one, one_mulVec]
    | succ i ih => exact pow_succ u i ▸ w919956 (pow_mem k i).2.1 k.2.1 ih h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt w271445
  refine w597205 (p i) ?_
  rw [norm_sub_rev, show (u ^ i).1 - u⁻¹.1 = (u.1 ^ (0 + i + 1) - 1) * u⁻¹.1 by
    rw [sub_mul, one_mul, pow_succ, mul_assoc, u.mul_inv, mul_one, zero_add, Units.val_pow_eq_pow_val]]
  exact (w962180 k.2.2 _).trans d.le
variable (L 𝔥 m) in
def v747052 : Subgroup (v508713 n l) where
  carrier := {g | g ∈ w216463 l L ∧ v139598 𝔥 m g.1}
  mul_mem' a b := ⟨mul_mem a.1 b.1, w919956 a.1.2.1 b.1.2.1 a.2 b.2⟩
  one_mem' := ⟨one_mem _, w526161 fun a v => by rwa [Units.val_one, one_mulVec]⟩
  inv_mem' a := ⟨inv_mem a.1, w614067 a.1 a.2⟩
theorem w750914 {a b : v508713 n l} (p : a ∈ w216463 l L) (q : b ∈ w216463 l L) (d : ‖b.1 - a.1‖ ≤ ‖(l : ℚ_[l])‖ ^ m) : a⁻¹ * b ∈ v747052 m L 𝔥 :=
  ⟨mul_mem (inv_mem p) q, w597205 (v747052 m L 𝔥).one_mem.2 (by
    rw [← inv_mul_cancel a, Units.val_mul, Units.val_mul, ← mul_sub]; exact (w110838 p.2.2 _).trans d)⟩
theorem w924134 {u : v508713 n l} : u ∈ w216463 l L ↔ w490593 L u.1 := by
  rw [w490593, ← coe_units_inv, w695490.w002831 one_pos.le, w695490.w002831 one_pos.le]
  exact and_congr_left' ⟨fun h => ⟨u.isUnit, h⟩, And.right⟩
theorem w422817 (h : w490593 L g) : ∃ u ∈ w216463 l L, u.1 = g := ⟨h.1.1.unit, w924134.2 h, rfl⟩
variable (L l) in
def w276613 : Subgroup (v508713 n l) where
  carrier := {g | w954675 L g.1 ∧ g.1 ∈ v642264 L ℚ_[l]}
  mul_mem' a b := ⟨a.1.mul b.1, mul_mem a.2 b.2⟩
  one_mem' := ⟨(w265755 L).one_mem.2, one_mem _⟩
  inv_mem' {g} a := ⟨a.1.v308409 g.mul_inv, w360859 a.2 g.mul_inv⟩
def w612598 (c : ε ∈ v325187 L ℚ_[l]) (i : ε * ε = ε) : w276613 l L →* v508713 n l :=
  MonoidHom.toHomUnits ⟨⟨fun g => f670928 ε g.1.1, w581372⟩, fun a _ => w060225 i (w160964.1 a.2.2 ε c)⟩
section
variable {c : ε ∈ v325187 L ℚ_[l]} {i : ε * ε = ε} {u : w276613 l L}
theorem w522165 (b : ‖ε‖ ≤ 1) (p : ‖ε * u.1.1‖ ≤ 1) (q : ‖ε * u.1⁻¹.1‖ ≤ 1) : w612598 c i u ∈ w216463 l L :=
  have e : ‖1 - ε‖ ≤ 1 := w881442 (b := 0) (by rw [sub_zero]; exact v551004) (by rwa [zero_sub, norm_neg])
  ⟨w133990 c i u.2.1, (norm_add_le_max _ _).trans (max_le p e), (norm_add_le_max _ _).trans (max_le q e)⟩
theorem w729035 (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) : v139598 𝔥 m (w612598 c i u).1 ↔ v139598 𝔥 m u.1.1 := forall₂_congr fun a v => by
  rw [show (w612598 c i u).1 *ᵥ a = u.1.1 *ᵥ a by
    rw [← h a v, mulVec_mulVec, mulVec_mulVec, w160964.1 u.2.2 ε c]
    exact congrArg (· *ᵥ a) (w685192 i (w160964.1 u.2.2 ε c))]
end
omit [Fact l.Prime] in
theorem w478365 {N N' : ℕ} {α β : w427199 n ℚ} (a : w962158 N α) (b : w962158 N' β) : w962158 (N * N') (α * β) := by
  obtain ⟨a1, a2, A, A', a3, w560602⟩ := a
  obtain ⟨w747348, w583709, B, B', w462446, w810668⟩ := b
  refine ⟨Nat.mul_pos a1 w747348, det_mul α β ▸ mul_ne_zero a2 w583709, A * B, B' * A', (map_mul (v930430 ℚ) _ _).trans ?_, (map_mul (v930430 ℚ) _ _).trans ?_⟩
  · rw [show v930430 ℚ A = _ from a3, show v930430 ℚ B = _ from w462446, smul_mul_smul_comm, Nat.cast_mul]
  · rw [show v930430 ℚ B' = _ from w810668, show v930430 ℚ A' = _ from w560602, smul_mul_smul_comm, Nat.cast_mul, mul_comm, Matrix.mul_inv_rev]
omit [Fact l.Prime] in
theorem w842341 (γ : w473129 n) : w962158 1 (w608183.w858857 γ).1 := ⟨one_pos, ((isUnit_iff_isUnit_det _).1 (w608183.w858857 γ).isUnit).ne_zero, γ.1, γ⁻¹.1,
  by rw [Nat.cast_one, one_smul]; rfl, by rw [Nat.cast_one, one_smul, ← coe_units_inv]; rfl⟩
omit [Fact l.Prime] in
theorem v302180 {A B : Type} [Inhabited A] {S : Set A} {s : Finset B} {R : A → B → Prop} (h : ∀ a ∈ S, ∃ t ∈ s, R a t) :
    ∃ s' : Finset A, s'.card ≤ s.card ∧ ∀ a ∈ S, ∃ a' ∈ s', a' ∈ S ∧ ∃ t, R a t ∧ R a' t := by
  classical
  choose! f q using fun t (u : ∃ a, a ∈ S ∧ R a t) => u
  exact ⟨s.image f, Finset.card_image_le, fun a u => let ⟨t, v, w⟩ := h a u
    ⟨f t, Finset.mem_image_of_mem f v, (q t ⟨a, u, w⟩).1, t, w, (q t ⟨a, u, w⟩).2⟩⟩

variable {D : w063846} {𝔥 : w579530 D.n ℚ_[l]} {γ : w473129 D.n} {ε T : w427199 D.n ℚ_[l]}
abbrev w511522 (l : ℕ) [Fact l.Prime] : w473129 n →* v508713 n l := (w608183.w733344 l).comp w608183.w858857
theorem w991834 (γ : w473129 n) : (w511522 l γ).1 = w954871 l γ.1 := w112189 _
variable (m 𝔥) in
def w915440 : Subgroup (w473129 D.n) := D.w499190 3 ⊓ (v747052 m D.L 𝔥).comap (w511522 l)
theorem w324636 {M : ℕ} (h : γ ∈ D.w499190 M) : w511522 l γ ∈ w216463 l D.L :=
  ⟨w991834 (l := l) γ ▸ w787498 (((w229411 D M).1 γ).1 h).1, w991834 (l := l) γ ▸ nz _, by rw [← map_inv, w991834]; exact nz _⟩
theorem w525841 (h : γ ∈ D.w499190 3) (c : w217210 (l ^ m) γ.1 1) : γ ∈ w915440 m 𝔥 := ⟨h, w324636 h, w597205 (v747052 m D.L 𝔥).one_mem.2 (by
  rw [w991834, Units.val_one, ← w460459]; exact (w968726 (by positivity)).2 (w577697.1 c))⟩
theorem w857985 {j : ℕ} (h : m ≤ j) : w816164 D (w915440 m 𝔥) (15 * l ^ j) := ⟨Nat.mul_pos (by decide) (v023688 j), Dvd.dvd.mul_right (by decide) _,
  fun γ u => w525841 (w590302.w912113 (Dvd.dvd.mul_right (by decide) _) u) (w825642 ((pow_dvd_pow l h).mul_left 15) (((w229411 D _).1 γ).1 u).2),
  inf_le_left⟩
variable (l) in
theorem v498322 (w236842 : w240050.w980100.w912355) (w597550 : w102596 D) : ∃ r > 0, ∀ (𝔥 : w579530 D.n ℚ_[l]) (m : ℕ) (s : Finset (w427199 D.n ℚ_[l])),
    (∀ g ∈ s, w490593 D.L g ∧ w625294 r g 1 ∧ ∀ g' ∈ s, v139598 𝔥 m (g⁻¹ * g') → g = g') → s.card ≤ (w915440 m 𝔥).relIndex (D.w499190 3) := by
  obtain ⟨r, w228715, H⟩ := w541783.w955998 D l (D.w499190 3) le_rfl (w907363 w236842 w597550 three_pos dvd_rfl)
  refine ⟨r, w228715, fun 𝔥 m s h => ?_⟩
  have p := pow_pos (w575353 (l := l)) m
  choose f f1 f2 using fun g : s => H g (h g g.2).1.1 (h g g.2).2.1 _ p
  choose u u1 w780697 using fun g : s => w422817 (h g g.2).1
  haveI : NeZero (l ^ m) := ⟨(v023688 m).ne'⟩
  haveI : ((w915440 m 𝔥).subgroupOf (D.w499190 3)).FiniteIndex := Subgroup.finiteIndex_of_le
    (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod (l ^ m)))).comp (D.w499190 3).subtype).ker) fun γ q =>
      w525841 γ.2 (w014140.2 ((congrArg Units.val q).trans (Matrix.map_one _ (map_zero _) (map_one _)).symm))
  have q : ∀ g, (u g)⁻¹ * w511522 l (f g) ∈ v747052 m D.L 𝔥 := fun g => w750914 (u1 g) (w324636 (f1 g)) (w780697 g ▸ ((w015743 p).2 (f2 g)).le)
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun g => (QuotientGroup.mk ⟨f g, f1 g⟩ : D.w499190 3 ⧸ (w915440 m 𝔥).subgroupOf _)) fun g g' e =>
    Subtype.ext ((h g g.2).2.2 g' g'.2 ?_)
  have := mul_mem (mul_mem (q g) (show w511522 l ((f g)⁻¹ * f g') ∈ _ from (QuotientGroup.eq.1 e).2)) (inv_mem (q g'))
  rw [map_mul, map_inv, show (u g)⁻¹ * w511522 l (f g) * ((w511522 l (f g))⁻¹ * w511522 l (f g')) * ((u g')⁻¹ * w511522 l (f g'))⁻¹ = (u g)⁻¹ * u g' by
    group] at this
  rw [← w780697, ← w780697, ← coe_units_inv]
  exact this.2
omit [Fact l.Prime] in
theorem w451526 {g : w608183.w476069 D.n} (a : D.Hom D g.1) (b : g.1 ∈ v642264 D.L ℚ) : g ∈ w608183.Q D :=
  ⟨⟨⟨a.1, w954675.v308409 a.1 g.mul_inv⟩, fun X c => (w723328.1 b X c).symm, fun X c => (w723328.1 (w360859 b g.mul_inv) X c).symm⟩,
    Subgroup.subset_closure a⟩
omit [Fact l.Prime] in
theorem w396008 (ul : w835103) (h : γ ∈ D.w499190 3) : w692049.w277309 γ.1 ∈ v642264 D.L ℚ :=
  w723328.2 (ul D 2 3 Nat.prime_two le_rfl (by decide) _ (w573008 two_pos h))
theorem w085313 {g : w608183.w476069 D.n} (h : g ∈ w608183.Q D) : w608183.w733344 l g ∈ w276613 l D.L :=
  have a : w954675 D.L g.1 := h.1.1.1
  have b : g.1 ∈ v642264 D.L ℚ := w723328.2 fun X c => (h.1.2.1 X c).symm
  show w954675 D.L (w246276 ℚ_[l] g.1) ∧ w246276 ℚ_[l] g.1 ∈ v642264 D.L ℚ_[l] from ⟨w473014 (Rat.castHom ℚ_[l]) a, w661603 b⟩
omit [Fact l.Prime] in
theorem w892461 {Γ Ξ w264715 d} (h : v523025 D Γ w264715 d) (e : Ξ ⊆ w264715) : v523025 D Γ Ξ d :=
  let ⟨k, U, x, d, p, q, H⟩ := h
  ⟨k, U, x, d, p, q, fun y u => H y (e u)⟩
variable (T 𝔥 m) in
def w026565 (c : ε ∈ v325187 D.L ℚ_[l]) (i : ε * ε = ε) (N : ℕ) : Set (w608183.w476069 D.n) := {δ | δ ∈ w608183.Q D ∧ δ ≠ 1 ∧ w962158 N δ.1 ∧
  ∃ κ : w276613 l D.L, (w608183.w733344 l δ * κ.1).1 = κ.1.1 * T ∧ w612598 c i κ ∈ v747052 m D.L 𝔥}
set_option maxHeartbeats 800000 in
theorem w981709 (w085426 : w608183.w307487) (ul : w835103) {w r Δ : ℕ} {z : _ → Fin r → ℂ} (em : W.v200799 D 3 w z Δ) (N : ℕ) (c : ε ∈ v325187 D.L ℚ_[l])
    (i : ε * ε = ε) (b : ‖ε‖ ≤ 1) (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) (t : T * ε = ε * T) : ∃ C, ∀ (m : ℕ) (s : Finset (w427199 D.n ℚ_[l])) Ξ,
    (∀ g, w490593 D.L g → g * T = T * g → ∃ g' ∈ s, w490593 D.L g' ∧ v139598 𝔥 m (g'⁻¹ * g)) →
    (∀ y ∈ Ξ, y ∈ D.X ∧ ∃ δ ∈ w026565 m 𝔥 T c i N, w039537 δ.1 y = y) → v523025 D (w915440 m 𝔥) Ξ (s.card * C) := by
  obtain ⟨c₀, w085426⟩ := w085426 D.n
  refine ⟨(Δ + N + 2) ^ c₀, fun m s Ξ hs w943557 => ?_⟩
  have lq : ∀ g ∈ (D.w499190 3).map w608183.w858857, g ∈ w608183.Q D ∧ w962158 1 g.1 ∧ w608183.w733344 l g ∈ w216463 l D.L := by
    rintro _ ⟨γ, u, rfl⟩
    exact ⟨w451526 (w573008 two_pos u).1 (w396008 ul u), w842341 γ, w324636 u⟩
  have w568829 : ∀ u : w276613 l D.L, u.1 ∈ w216463 l D.L → w612598 c i u ∈ w216463 l D.L := fun u k => w522165 b (w217714 b k.2.1) (w217714 b k.2.2)
  refine w892461 (w085426 D w r z Δ N _ s.card (w915440 m 𝔥)
    (fun δ => {g | δ.2 = δ.1 ∧ g ∈ (D.w499190 3).map w608183.w858857 ∧ g⁻¹ * δ.1 * g ∈ w026565 m 𝔥 T c i N}) le_rfl em (w857985 le_rfl) fun δ => ⟨?_, ?_⟩)
    fun y u => ?_
  rotate_right
  · obtain ⟨v, δ, a, e⟩ := w943557 y u
    exact ⟨(δ, δ), 1, ⟨rfl, one_mem _, by simpa using a⟩, y, v, e, e, ((congrArg (· *ᵥ y) w261683).trans (one_mulVec y)).symm⟩
  · rintro g ⟨e, u, a⟩
    have e' : δ.1 = g * (g⁻¹ * δ.1 * g) * g⁻¹ := by group
    have o : δ.1 ∈ w608183.Q D ∧ w962158 N δ.1.1 := e' ▸ ⟨mul_mem (mul_mem (lq g u).1 a.1) (inv_mem (lq g u).1), by
      simpa only [one_mul, mul_one, Units.val_mul] using w478365 (w478365 (lq g u).2.1 a.2.2.1) (lq _ (inv_mem u)).2.1⟩
    refine ⟨(lq g u).1, fun z => a.2.1 (by simp [z]), by simpa [e] using o, fun γ v => ⟨by rw [e], mul_mem v u, ?_⟩⟩
    rwa [show (γ * g)⁻¹ * (γ * δ.1 * γ⁻¹) * (γ * g) = g⁻¹ * δ.1 * g by group]
  · have e : ∀ g, g ∈ (D.w499190 3).map w608183.w858857 → g⁻¹ * δ.1 * g ∈ w026565 m 𝔥 T c i N → ∃ κ g' : w276613 l D.L, g'.1 = w608183.w733344 l g ∧
        w612598 c i κ ∈ v747052 m D.L 𝔥 ∧ (w608183.w733344 l δ.1).1 * (g' * κ).1.1 = (g' * κ).1.1 * T := fun g u ⟨_, _, _, κ, a, a'⟩ =>
      ⟨κ, ⟨_, w085313 (lq g u).1⟩, rfl, a', show _ * (w608183.w733344 l g * κ.1).1 = (w608183.w733344 l g * κ.1).1 * T by
        rw [Units.val_mul _ κ.1, mul_assoc, ← a, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, map_mul, map_mul, map_inv]
        exact congrArg _ (by group)⟩
    by_cases z : ∃ g, g ∈ (D.w499190 3).map w608183.w858857 ∧ g⁻¹ * δ.1 * g ∈ w026565 m 𝔥 T c i N
    swap
    · exact ⟨∅, Nat.zero_le _, fun g u => (z ⟨g, u.2⟩).elim⟩
    obtain ⟨g₀, u₀, a₀⟩ := z
    obtain ⟨w568087, g₁, e₀, p₀, q₀⟩ := e g₀ u₀ a₀
    have k₀ : w612598 c i (g₁ * w568087) ∈ w216463 l D.L := map_mul (w612598 c i) _ _ ▸ mul_mem (w568829 _ (e₀ ▸ (lq _ u₀).2.2)) p₀.1
    generalize g₁ * w568087 = v at q₀ k₀
    obtain ⟨s', s1, s2⟩ := v302180 (s := s) (S := {g | g ∈ (D.w499190 3).map w608183.w858857 ∧ g⁻¹ * δ.1 * g ∈ w026565 m 𝔥 T c i N}) (R := fun g t =>
      ∃ (g' : w276613 l D.L) (u : v508713 D.n l), g'.1 = w608183.w733344 l g ∧ u.1 = t ∧ u⁻¹ * ((w612598 c i v)⁻¹ * w612598 c i g') ∈ v747052 m D.L 𝔥) fun g u => by
        obtain ⟨κ, g', e1, p, q⟩ := e g u.1 u.2
        have k : w612598 c i (v⁻¹ * (g' * κ)) ∈ w216463 l D.L := by
          rw [map_mul, map_mul, map_inv]
          exact mul_mem (inv_mem k₀) (mul_mem (w568829 _ (e1 ▸ (lq _ u.1).2.2)) p.1)
        have cm : Commute (v.1⁻¹.1 * (g' * κ).1.1) T := by
          rw [commute_iff_eq, mul_assoc, ← q, ← mul_assoc, ← mul_assoc, (Units.inv_mul_eq_iff_eq_mul _).2 (((Units.eq_mul_inv_iff_mul_eq _).2
            q₀).trans (mul_assoc _ _ _))]
        obtain ⟨t', t1, t2, w823203⟩ := hs _ (w924134.1 k) (((Commute.symm t).mul_left cm).add_left ((Commute.one_left T).sub_left (Commute.symm t)))
        obtain ⟨u', u1, rfl⟩ := w422817 t2
        have := mul_mem (show u'⁻¹ * _ ∈ v747052 m D.L 𝔥 from ⟨mul_mem (inv_mem u1) k, by rwa [← coe_units_inv] at w823203⟩) (inv_mem p)
        rw [map_mul, map_mul, map_inv, mul_assoc, mul_assoc, mul_inv_cancel_right] at this
        exact ⟨_, t1, g', u', e1, rfl, this⟩
    refine ⟨s', s1, fun g u => ?_⟩
    obtain ⟨a, a1, a2, _, ⟨g', u', e1, rfl, p⟩, g'', u'', e2, w694113, p'⟩ := s2 g u.2
    obtain ⟨γ, w, w033666⟩ := mul_mem (inv_mem a2.1) u.2.1
    have := mul_mem (inv_mem p') p
    rw [Units.ext w694113, show (u'⁻¹ * ((w612598 c i v)⁻¹ * w612598 c i g''))⁻¹ * (u'⁻¹ * ((w612598 c i v)⁻¹ * w612598 c i g')) = (w612598 c i g'')⁻¹ * w612598 c i g' by
      group, ← map_inv, ← map_mul] at this
    refine ⟨a, a1, γ, ⟨w, w324636 w, ?_⟩, w033666⟩
    rw [MonoidHom.comp_apply, w033666, map_mul, map_inv, ← e1, ← e2]
    have r := (w729035 h).1 this.2
    rwa [Subgroup.coe_mul, Subgroup.coe_inv] at r
end w581521.E7
