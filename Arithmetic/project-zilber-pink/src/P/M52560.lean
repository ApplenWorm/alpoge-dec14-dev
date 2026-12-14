import P.M97337
import P.M52210
import P.M47687
import P.M84514

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace w581521.w245920.v413950
open Matrix MvPolynomial Filter IsLocalRing
open w933418 (w940399 v159054 w289150 w132440 v921748 v088177 Lift)
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} [hp : Fact p.Prime] (u : w938593 p)

theorem v527400 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
theorem w529127 {x : u.W} {n : ℕ} : (p : u.W) ^ n ∣ x ↔ u.v.ν x ≤ (p : ℝ)⁻¹ ^ n := by
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ ^ n := pow_pos (inv_pos.2 (Nat.cast_pos.2 u.v.hp.1.pos)) n
  have e : u.v.ν (p ^ n) = (p : ℝ)⁻¹ ^ n := by rw [map_pow, u.v.hp.2]
  refine ⟨fun ⟨y, k⟩ => ?_, fun h => ⟨⟨x / p ^ n, (u.hW _).2 ⟨div_mem ((u.hW x).1 x.2).1 (pow_mem (natCast_mem _ p) n), by
    rwa [map_div₀, e, div_le_one p0]⟩⟩, Subtype.ext (mul_div_cancel₀ x.1 (pow_ne_zero n (Nat.cast_ne_zero.2 u.v.hp.1.ne_zero))).symm⟩⟩
  rw [show x.1 = p ^ n * y from congrArg Subtype.val k, map_mul, e]
  exact mul_le_of_le_one_right p0.le ((u.hW y).1 y.2).2
theorem w068083 : IsAdicComplete (Ideal.span {(p : u.W)}) u.W := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 p.cast_nonneg) (v527400 (p := p))
  simp only [v387518, w529127, sub_zero, AddSubgroupClass.coe_sub]
  refine ⟨fun x h => Subtype.ext (u.v.ν.eq_zero.1 ((ge_of_tendsto' t h).antisymm (u.v.ν.nonneg _))), fun f h => ?_⟩
  obtain ⟨a, l, k⟩ := u.w619158 (fun n => f n) (squeeze_zero (fun _ => u.v.ν.nonneg _) (fun n => (u.v.ν.map_sub _ _).trans_le
    (h n.le_succ)) t)
  have b : ∀ n, u.v.ν (f n - a) ≤ (p : ℝ)⁻¹ ^ n := fun n => (ge_of_tendsto (l.const_add _) ((eventually_ge_atTop n).mono fun m e =>
    (u.v.ν.sub_le _ (f m) a).trans (add_le_add (h e) le_rfl))).trans_eq (add_zero _)
  refine ⟨⟨a, (u.hW a).2 ⟨k fun i => ((u.hW _).1 (f i).2).1, ?_⟩⟩, b⟩
  rw [← sub_add_cancel a (f 0)]
  exact (u.v.w173738 _ _).trans (max_le ((u.v.ν.map_sub _ _).trans_le ((b 0).trans_eq (pow_zero _))) ((u.hW _).1 (f 0).2).2)
theorem w247127 {x : u.W} : (p : u.W) ∣ x ↔ u.v.ν x < 1 := by
  rw [← pow_one (p : u.W), w529127, pow_one]
  exact ⟨fun h => h.trans_lt v527400, u.w420516.1 _ ((u.hW x).1 x.2).1⟩
def w215264 : ℤ_[p] →+* u.W := (u.j.comp PadicInt.Coe.ringHom).codRestrict u.W fun a =>
  (u.hW _).2 ⟨(u.hj _).1, (u.hj _).2.trans_le a.2⟩
variable {u} {u' : w938593 p} {w : v921748 p}
def w616812 (e : w353565 u w) : u.W →+* w.V := u.W.subtype.codRestrict w.V fun a => (e _).2 ((u.hW _).1 a.2).2
theorem w186656 (e : w353565 u w) : Nonempty ((u.W ⧸ Ideal.span {(p : u.W)}) ≃+* ResidueField w.V) := by
  refine ⟨(Ideal.quotEquivOfEq (Ideal.ext fun x => ?_)).trans
    (RingHom.quotientKerEquivOfSurjective (f := (residue w.V).comp (w616812 e)) fun r => ?_)⟩
  · exact Ideal.mem_span_singleton.trans ((w247127 u).trans ((A.v269580 e).symm.trans (w620971 (w616812 e x))))
  · obtain ⟨a, rfl⟩ := residue_surjective r
    obtain ⟨b, m, l⟩ := u.w420516.2 a ((e _).1 a.2)
    have t : b ∈ u.W := (u.hW b).2 ⟨m, (e _).1 (by simpa using sub_mem a.2 ((e _).2 l.le))⟩
    exact ⟨⟨b, t⟩, (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((w620971 (a - w616812 e ⟨b, t⟩)).1 ((A.v269580 e).2 l)))).symm⟩
def w077113 {τ : w509195} (h : v463352 u u' τ) : u.W ≃+* u'.W := τ.restrict u.W u'.W fun x => by rw [u.hW, u'.hW, h.1, h.2]
theorem w739907 {σ : w509195} (h : σ ∈ u.G ∅) : v463352 u u σ :=
  ⟨h.1, fun a => ⟨fun m => σ.injective (h.2.1 _ m) ▸ m, fun m => (h.2.1 a m).symm ▸ m⟩⟩
def w580312 (u u' : w938593 p) : Prop := ∀ b, IsAlgebraic ℚ (u.j b) → u'.j b = u.j b
variable {D : w063846} {C : D.v410370}
theorem w794563 (fn : w365847) {d α τ y y₁ y₂} {a a' : w427199 D.n ℤ_[p]} (hk : w940399 D D d α) (i : w316979 D α) (m : w704268 C τ y y₁ a)
    (m' : w704268 C τ (v159054 α y) y₂ a') (un : IsUnit (v729306 a)) (k : w316979 D (v729306 a)) (k' : w316979 D (v729306 a')) :
    ∃ β, w940399 D D d β ∧ w316979 D β ∧ y₂ = v159054 β y₁ := by
  obtain ⟨d0, h, α', h', e, -, den⟩ := hk
  obtain ⟨v, m, c⟩ := m
  obtain ⟨v', m', c'⟩ := m'
  obtain ⟨β, b, ⟨n, A, B, n0, l1, w079641, l⟩, q⟩ := fn D D C C τ α y y₁ y₂ v v' h m m'
  have t : α'.map (Rat.cast : ℚ → ℝ) *ᵥ v159054 α y = y := by
    rw [v159054, mulVec_mulVec, ← Rat.coe_castHom, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  obtain ⟨β', b', ⟨n', A', B', w894717, w850354, w585468, l'⟩, -⟩ := fn D D C C τ α' _ y₂ y₁ v' v h' m' (t.symm ▸ m)
  have r := w135865 n0 l1 w079641 l c c'
  have r' := w135865 w894717 w850354 w585468 l' c' c
  have o : β' * β = 1 := Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective (un.mul_right_cancel (by
    show (β' * β).map _ * a.map _ = (1 : w427199 D.n ℚ).map _ * a.map _
    rw [Matrix.map_mul, mul_assoc, ← r, ← mul_assoc, ← r', mul_assoc, ← Matrix.map_mul, e,
      Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul]))
  obtain ⟨I, -, hI⟩ := C.inv _ _ _ _ m
  obtain ⟨I', -, hI'⟩ := C.inv _ _ _ _ m'
  exact ⟨β, ⟨d0, b, β', b', o, mul_eq_one_comm.1 o, fun i j => ⟨w805287 n0 l1 w079641 (l n n0) (hI n n0) (fun i j => (den i j).1) i j,
    w805287 w894717 w850354 w585468 (l' n' w894717) (hI' n' w894717) (fun i j => (den j i).2) j i⟩⟩,
    fun Q hQ => w231743.w783540 un (k Q hQ) (k' Q hQ) (i Q hQ) r, q⟩
variable (C) (S : w938593 p → (w509195 → w427199 D.n ℤ_[p]) → w427199 D.n ℂ) (Q : MvPolynomial (Fin D.n) ℚ)
structure w632472 (z : ℂ) : Prop where
  al : IsAlgebraic ℚ z
  w959335 : ∀ F : Subfield ℂ, z ∈ F → C.ζ 3 ∈ F
  w093127 : ∀ (τ : w509195) y y' v, τ z = z → C.w180751 τ y y' v → ∃ a : w427199 D.n ℤ_[p], w704268 C τ y y' a ∧ IsUnit (v729306 a) ∧ w316979 D (v729306 a)
  ex : ∀ (u : w938593 p) y, v542217 C u.K y → ∃! θ, Val C S u y θ
  m1 : ∀ (u u' : w938593 p) τ y y' θ θ' (a : w427199 D.n ℤ_[p]), v463352 u u' τ → w704268 C τ y y' a → w316979 D (v729306 a) → Val C S u y θ → Val C S u' y' θ' →
    aeval θ' Q = τ (aeval θ Q)
  w066881 : ∀ (u : w938593 p) j α y θ θ', w940399 D D (p ^ j) α → w316979 D α → Val C S u y θ → Val C S u (v159054 α y) θ' → aeval θ' Q = aeval θ Q
  w894543 : ∀ (u : w938593 p) y θ i (η : ℝ), Val C S u y θ → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' θ', Val C S u y' θ' →
    (∀ j, u.v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → u.v.ν (aeval θ' Q - aeval θ Q) < η
  w273546 : ∀ (u : w938593 p) a, ((∀ σ ∈ u.G ∅, σ a = a) → a ∈ u.K) ∧ (a ∈ u.K → u.v.σ a = a → a ∈ u.j.range)
def w503246 (u : w938593 p) (v : Fin (C.r 3) → ℂ) (q : ℂ) : Prop := ∃ y θ, w300491 C y v ∧ Val C S u y θ ∧ q = aeval θ Q
variable {C S Q} {z : ℂ}
theorem w632472.pm (X : w632472 C S Q z) {τ : w509195} (h : τ z = z) {y y' v v'} (a : w300491 C y v) (a' : w300491 C y' v') (e : ∀ j, τ (v j) = v' j) :
    ∃ a : w427199 D.n ℤ_[p], w704268 C τ y y' a ∧ IsUnit (v729306 a) ∧ w316979 D (v729306 a) :=
  (a.w538610 a' (X.w959335 (RingHom.eqLocusField τ.toRingHom (RingHom.id ℂ)) h) e).elim fun v => X.w093127 τ y y' v h
theorem w632472.v481252 (X : w632472 C S Q z) {τ : w509195} (i : v463352 u u' τ) (h : τ z = z) {v v' q q'} (e : ∀ j, τ (v j) = v' j) (a : w503246 C S Q u v q)
    (a' : w503246 C S Q u' v' q') : q' = τ q := by
  obtain ⟨y, θ, a, b, rfl⟩ := a
  obtain ⟨y', θ', a', b', rfl⟩ := a'
  obtain ⟨g, m, -, k⟩ := X.pm h a a' e
  exact X.m1 u u' τ y y' θ θ' g i m k b b'
theorem w632472.val (X : w632472 C S Q z) (h : z ∈ u.K) {y v} (a : w300491 C y v) (e : ∀ j, v j ∈ u.K) : ∃ θ, Val C S u y θ :=
  (X.ex u y ⟨a.1, X.w959335 _ h, fun i j => by
    have := a.v964276 j i
    rw [w022064] at this
    rw [this]; exact div_mem (e i) (e j)⟩).exists
variable {s : v088177} {K : IntermediateField ℚ ℂ} {N : ℕ} {𝒢 : Set (w132440 C s K N)} {𝔱 : w508236 D.n} {𝒜 : Set (w289150 w C s 3)}
  (A : w013798 𝒢 𝔱 𝒜) (w857491 : w353565 u w) (hK : ∀ a ∈ K, a ∈ u.j.range) {b : w289150 w C s 3} (hb : b ∈ 𝒜) {g : w132440 C s K N} {ι : g.R →+* b.R}
  (w991681 : w123711 b g ι)
include A w857491 hK hb w991681
theorem w013798.w715738 (w412269 : w580312 u u') (x : b.R →+* u'.W) : ∃ y E, g.w662836 (u'.W.subtype.comp (x.comp ι)) y E := (g.all _).2 fun a => by
  obtain ⟨β, e⟩ := hK _ (a : K).2
  have v : ∀ ξ : b.R →+* w.V, (ξ (ι (g.o a)) : ℂ) = u.j β := fun ξ => by
    obtain ⟨y, E, o⟩ := A.all b hb ξ
    exact ((g.all _).1 ⟨y, w991681 ξ y E o⟩ a).trans e.symm
  haveI := A.dom b hb
  obtain ⟨ξ, -⟩ := A.w345994 hb (r := 1) fun h => one_ne_zero ((map_one _).symm.trans (v708161.2 h))
  let α : ℤ_[p] := ⟨β, (u.hj β).2.symm.trans_le ((congrArg u.v.ν (v ξ)).symm.trans_le ((w857491 _).1 (ξ _).2))⟩
  have := w220534 (w068083 u') (w215264 u') (α := α) (r := ι (g.o a)) (fun n => A.w103272 hb n fun ξ => by
    have t := map_dvd ((w616812 w857491).comp (w215264 u)) (Ideal.mem_span_singleton.1 (α.appr_spec n))
    rw [map_pow, map_natCast, map_sub, map_natCast, dvd_sub_comm] at t
    rwa [map_sub, map_natCast, show ξ (ι (g.o a)) = (w616812 w857491).comp (w215264 u) α from Subtype.ext (v ξ)]) x
  have al : IsAlgebraic ℚ ((a : K) : ℂ) := ((a.isIntegral_coe.tower_top (A := ℚ)).isAlgebraic).algHom K.val
  exact (congrArg Subtype.val this).trans ((w412269 β (e.symm ▸ al)).trans e)
variable (aut : w810138.F.w781405) (w642907 : w244012) (fn : w365847) {α : ℤ_[p]} (X : w632472 C S Q (u.j α)) {φ : b.R →+* b.R} {δ : w427199 D.n ℚ} {n : ℕ}
  (w384715 : Lift b φ) (hk : w940399 D D (p ^ n) δ) (w512468 : w316979 D δ)
  (w875373 : ∀ x y E, b.w662836 x y E → ∃ γ ∈ D.w499190 3, ∃ E', b.w662836 (x.comp φ) (v159054 δ (v089970 γ y)) E')
include aut w642907 fn X hk w512468 w875373
omit hK in
theorem w013798.w682459 (w412269 : w580312 u u') (x : b.R →+* u'.W) (w842588 : ∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) {q q'}
    (a : w503246 C S Q u' (fun l => x (ι (g.f l))) q) (a' : w503246 C S Q u' (fun l => x (φ (ι (g.f l)))) q') : q' = q := by
  obtain ⟨y, θ, a, v, rfl⟩ := a
  obtain ⟨y', θ', a', v', rfl⟩ := a'
  haveI := A.dom b hb
  haveI := w581521.w476154.G.w197625 u
  obtain ⟨l1, w079641⟩ := w642907 p u w w857491 _ b.R b.t ⟨b.w589363, b.w619158⟩ (A.dom b hb) b.w368920
  obtain ⟨ξ, -⟩ := A.w345994 hb (r := 1) fun h => one_ne_zero ((map_one _).symm.trans (v708161.2 h))
  obtain ⟨ξ, m, -⟩ := l1 ((residue w.V).comp ξ)
  obtain ⟨F, -, hF⟩ := w079641 ((w.V.subtype.comp ξ).codRestrict u.W fun r => (u.hW _).2 ⟨m r, (w857491 _).1 (ξ r).2⟩)
  obtain ⟨r₀, h₀⟩ := w807671 b.w619158 α
  let r : Option (Fin (C.r 3) ⊕ Fin (C.r 3)) → b.R := fun o => o.elim r₀ (Sum.elim (fun l => ι (g.f l)) fun l => φ (ι (g.f l)))
  obtain ⟨ξ, h⟩ := w341665 ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (w581521.w476154.G.w621839 u).1) (w068083 u) (w215264 u)
    (fun _ _ e => Subtype.ext (u.j.injective (congrArg Subtype.val e))) b.w619158 F hF fun P : MvPolynomial _ ℤ => aeval r P
  obtain ⟨τ, t⟩ := w780765 (fun L c => (aut L c).1) r (u.W.subtype.comp ξ) (u'.W.subtype.comp x) (fun P e => h P (Subtype.ext e))
    (Subtype.val_injective.comp ((injective_iff_map_eq_zero x).2 fun r e => by_contra fun n => by
      obtain ⟨k, r', rfl, d⟩ := v236714 b.w619158 n
      rw [map_mul, map_pow, map_natCast, mul_eq_zero, or_iff_right (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))] at e
      exact d (w842588 _ (e.symm ▸ dvd_zero _))))
  have w317680 : τ (u.j α) = u.j α := (congrArg (fun a : u.W => τ a) (w220534 (w068083 u) (w215264 u) h₀ ξ)).symm.trans ((t none).trans
    ((congrArg Subtype.val (w220534 (w068083 u') (w215264 u') h₀ x)).trans (w412269 _ X.al)))
  obtain ⟨y₀, E, o⟩ := A.all b hb ((w616812 w857491).comp ξ)
  obtain ⟨γ, hγ, E', o'⟩ := w875373 _ _ _ o
  obtain ⟨c, m, un, k⟩ := X.pm w317680 ((w115587 w991681.w074208 o).v089970 hγ) a fun l => t (some (.inl l))
  obtain ⟨c', m', -, k'⟩ := X.pm w317680 (w115587 w991681.w074208 o') a' fun l => t (some (.inr l))
  obtain ⟨β, h1, h2, rfl⟩ := w794563 fn hk w512468 m m' un k k'
  exact X.w066881 u' n β y θ θ' h1 h2 v v'
include w384715
theorem w013798.v745273 (w412269 : w580312 u u') (x₀ : b.R →+* u'.W) (w842588 : ∀ r, (p : u'.W) ∣ x₀ r → (p : b.R) ∣ r) : ∃ q : ℚ_[p],
    ∀ x : b.R →+* u'.W, (∀ f, (p : u'.W) ∣ x f - x₀ f) → ∀ q', w503246 C S Q u' (fun l => x (ι (g.f l))) q' ↔ q' = u'.j q := by
  have w481483 : u'.j α = u.j α := w412269 _ X.al
  have w959505 : u.j α ∈ u'.K := w481483 ▸ (u'.hj _).1
  have w161593 : ∀ x : b.R →+* u'.W, ∃ q, w503246 C S Q u' (fun l => x (ι (g.f l))) q := fun x => by
    obtain ⟨y, E, o⟩ := A.w715738 w857491 hK hb w991681 w412269 x
    obtain ⟨θ, v⟩ := X.val w959505 (w724553 o) fun j => ((u'.hW _).1 (x _).2).1
    exact ⟨_, y, θ, w724553 o, v, rfl⟩
  have one : ∀ x : b.R →+* u'.W, (x (ι (g.f g.i)) : ℂ) = 1 := fun x => by
    obtain ⟨y, E, o⟩ := A.w715738 w857491 hK hb w991681 w412269 x
    exact ((w851343 o).2.2 _).trans (div_self (w851343 o).2.1)
  choose a ha using w161593
  have w768789 : v463352 u' u' u'.v.σ := ⟨fun a => (u'.v.fr a).1, u'.w007366⟩
  have w975828 : u'.v.σ (u.j α) = u.j α := w481483 ▸ w245920.A.v488983 u' u' u'.v.σ.toRingHom w768789.1 _
  obtain ⟨c1, c2⟩ := v413950.v745273 (w068083 u') (w077113 w768789) (fun a => (w247127 u').2 ((u'.v.fr a).2 ((u'.hW _).1 a.2).2)) φ
    (fun f => Ideal.mem_span_singleton.1 (w384715 f)) u'.v.ν u'.v.σ w768789.1 a x₀ (fun x h => (X.v481252 w768789 w975828
      (fun l => congrArg Subtype.val ((w077113 w768789).apply_symm_apply (x (φ (ι (g.f l))))))
      (ha (((w077113 w768789).symm.toRingHom.comp x).comp φ)) (ha (x.comp φ))).symm.trans
      (A.w682459 w857491 hb w991681 aut w642907 fn X hk w512468 w875373 w412269 x (fun r d => w842588 r (by simpa using d.sub (h r))) (ha x) (ha (x.comp φ))))
    fun x η h => by
      obtain ⟨y, θ, pt, v, e⟩ := ha x
      obtain ⟨ε, e0, H⟩ := X.w894543 u' y θ g.i η v (fun n => by simpa [w022064, n, one] using pt.v964276 g.i g.i) h
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one e0 (v527400 (p := p))
      refine ⟨N, fun x' d => ?_⟩
      obtain ⟨y', θ', w189535, v', e'⟩ := ha x'
      rw [e, e']
      refine H y' θ' v' fun j => ?_
      have t := pt.v964276 g.i j
      have t' := w189535.v964276 g.i j
      simp only [w022064, one, div_one] at t t'
      rw [t, t']
      exact ((w529127 u').1 (d _)).trans_lt hN
  obtain ⟨q, hq⟩ := (X.w273546 u' _).2 ((X.w273546 u' _).1 fun σ h => (X.v481252 (w739907 h) (h.2.1 _ w959505)
    (fun l => h.2.1 _ ((u'.hW _).1 (x₀ _).2).1) (ha x₀) (ha x₀)).symm) c2
  refine ⟨q, fun x h q' => ?_⟩
  rw [hq, ← c1 x h]
  exact ⟨X.v481252 (τ := RingEquiv.refl ℂ) ⟨fun _ => rfl, fun _ => Iff.rfl⟩ rfl (fun _ => rfl) (ha x), fun e => e ▸ ha x⟩
theorem w013798.w317477 (w552997 : w247135) (e : PowerSeries u.W →+* ℂ) : ∃ q : ℚ_[p], ∀ (u' : w938593 p) s' (x : b.R →+* u'.W) q', w043453 u e u' s' →
    w580312 u u' → (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) → w503246 C S Q u' (fun l => x (ι (g.f l))) q' → q' = u'.j q := by
  by_cases h : ∃ (u₁ : w938593 p) (s₁ : ℂ →+* ℂ) (x₁ : b.R →+* u₁.W), w043453 u e u₁ s₁ ∧ w580312 u u₁ ∧ ∀ r, (p : u₁.W) ∣ x₁ r → (p : b.R) ∣ r
  swap
  · exact ⟨0, fun u' s' x _ a b c => absurd ⟨u', s', x, a, b, c⟩ h⟩
  obtain ⟨u₁, s₁, x₁, g₁, a₁, i₁⟩ := h
  obtain ⟨q, hq⟩ := A.v745273 w857491 hK hb w991681 aut w642907 fn X w384715 hk w512468 w875373 a₁ x₁ i₁
  refine ⟨q, fun w188269 s₂ x₂ q' g₂ a₂ i₂ v => ?_⟩
  obtain ⟨_, w368920, -⟩ := b.w368920
  obtain ⟨m, t, ht⟩ := w083519 w368920
  choose r hr using fun i => Ideal.Quotient.mk_surjective (t i)
  have key : ∀ (u' : w938593 p) (x : b.R →+* u'.W), (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) → ∀ h : MvPolynomial (Fin m) ℤ,
      u'.v.ν (aeval (fun i => (x (r i) : ℂ)) h) < 1 ↔ (p : b.R) ∣ aeval r h := fun u' x i h => by
    rw [← show ((x (aeval r h) : u'.W) : ℂ) = aeval (fun i => (x (r i) : ℂ)) h from w303928 (u'.W.subtype.comp x) r h, ← w247127]
    exact ⟨i _, fun d => by simpa only [map_natCast] using map_dvd x d⟩
  obtain ⟨τ, iso, c⟩ := w552997 p u e w188269 u₁ s₂ s₁ (Fin m) (fun i => x₂ (r i)) (fun i => x₁ (r i)) g₂ g₁
    (fun i => ⟨((w188269.hW _).1 (x₂ _).2).2, ((u₁.hW _).1 (x₁ _).2).2⟩) fun h => (key w188269 x₂ i₂ h).trans (key u₁ x₁ i₁ h).symm
  let x := (w077113 iso).toRingHom.comp x₂
  have cg : w693447 p x = w693447 p x₁ := ht _ _ _ fun i => by
    rw [← hr i]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((w247127 u₁ (x := x (r i) - x₁ (r i))).2 (c i)))
  have w353001 := w245920.A.v488983 w188269 u₁ τ.toRingHom iso.1
  have := X.v481252 iso ((congrArg τ (a₂ _ X.al)).symm.trans ((w353001 _).trans (a₁ _ X.al))) (fun _ => rfl) v
    ((hq x (fun f => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun cg (w770129 p _ f)))) _).2 rfl)
  exact τ.injective (this.symm.trans (w353001 q).symm)

end w581521.w245920.v413950
