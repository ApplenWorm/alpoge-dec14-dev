import P.M66892
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.w413174
open Matrix w581521.L v011509 IsLocalRing
open w692049 (w555103)
open w380013 (w193074 w047994)
variable {n l : ℕ} {H : w555103 n l} {Λ Λ' : v574918 l} {ν μ ρ q : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {M M' N N' : w427199 n R} {v : Rˣ}
def w794519 (A : Subring R) : Subring (w427199 n R) := (A.subtype.mapMatrix : w427199 n A →+* w427199 n R).range
theorem w436783 : M ∈ w794519 A ↔ ∀ i j, M i j ∈ A :=
  ⟨fun ⟨M', e⟩ i j => e ▸ (M' i j).2, fun h => ⟨of fun i j => ⟨_, h i j⟩, rfl⟩⟩
theorem w003185 {a : R} (h : a ∈ A) (k : M ∈ w794519 A) : a • M ∈ w794519 A := w436783.2 fun i j => mul_mem h (w436783.1 k i j)
theorem w271482 (γ : w207723 H A) (h : M ∈ G H Λ A) : M ∈ w794519 A := w436783.2 (v011509.w740360 γ.d.two h)
variable (A v) in
def w775528 (M N : w427199 n R) : Prop := v⁻¹.1 • (M - N) ∈ w794519 A
theorem w775528.rfl : w775528 A v M M := by rw [w775528, sub_self, smul_zero]; exact zero_mem _
theorem w775528.mul (h : w775528 A v M N) (h' : w775528 A v M' N') (a : M' ∈ w794519 A) (b : N ∈ w794519 A) : w775528 A v (M * M') (N * N') := by
  convert add_mem (mul_mem h a) (mul_mem b h') using 1
  rw [w775528, smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_sub, sub_add_sub_cancel]
theorem w775528.v825352 (h : w775528 A v M N) (a : v.1 ∈ A) (b : N ∈ w794519 A) : M ∈ w794519 A := by
  simpa [smul_smul] using add_mem (w003185 a h) b
theorem w775528.w391106 (h : w775528 A v M N) {k k' : w427199 n R} (a : k ∈ w794519 A) (b : k' ∈ w794519 A) : w775528 A v (k * M * k') (k * N * k') := by
  convert mul_mem (mul_mem a h) b using 1
  rw [w775528, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
theorem w626910 {e : Rˣ} (h : e ∈ A.toSubmonoid.units) {x : R} : x * e ∈ A ↔ x ∈ A :=
  ⟨fun k => Units.mul_inv_cancel_right x e ▸ mul_mem k h.2, fun k => mul_mem k h.1⟩
theorem w469213 (γ : w207723 H A) {i j} (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) : ∃ c ∈ A, ∀ a : Rˣ,
    ∃ s ∈ w247045 H Λ ⊤, x H i a.1 = x H j (c * a⁻¹.1) * s * x H j (c * a⁻¹.1) := by
  have δ := (γ.map A.subtype).d.tow161820
  have hj := w885192 e hi
  obtain ⟨m, ν, c, hm⟩ := γ.d.w255345 j i hj ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := w755921 γ.d.tow161820 hm
  obtain ⟨r, r1, r2⟩ := w684264 up
  replace hp := congrArg A.subtype hp
  rw [map_mul, map_ofNat, map_intCast] at hp
  refine ⟨r, r1, fun a => ⟨_, ⟨w894972 c (w532924 e h) (-(r * a⁻¹.1)) a.1, _, w349312 δ c hp (by
    rw [mul_neg, ← mul_assoc, show A.subtype p * r = 1 from r2, one_mul, neg_mul, a.inv_mul]), _, w452039 c (w532924 e h),
      fun _ => _root_.rfl⟩, ?_⟩⟩
  rw [mul_assoc, mul_assoc, mul_eq_one_comm.1 (w528672 δ hj _), mul_one, ← mul_assoc, w528672 δ hj, one_mul]
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F]
section
variable {O : ValuationSubring F} {v : Fˣ} {g : w427199 n F}
instance : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
theorem w084739 : w047994 O v g ↔ w775528 O.toSubring v g 1 := by
  simp only [w047994, w775528, w436783, div_eq_inv_mul, Units.val_inv_eq_inv_val]
  rfl
theorem w620971 (d : v886995 O v) (a : O) : a ∈ maximalIdeal O ↔ v⁻¹.1 * a.1 ∈ O := by
  obtain ⟨-, h, e⟩ := d
  rw [e, Ideal.mem_span_singleton]
  exact ⟨fun ⟨b, f⟩ => f ▸ (v.inv_mul_cancel_left b.1).symm ▸ b.2, fun k => ⟨⟨_, k⟩, Subtype.ext (v.mul_inv_cancel_left _).symm⟩⟩
theorem w422235 (d : v886995 O v) {M : w427199 n O.toSubring} :
    (residue O.toSubring).mapMatrix M = 1 ↔ w775528 O.toSubring v (O.toSubring.subtype.mapMatrix M) 1 := by
  rw [w775528, ← map_one (residue O.toSubring).mapMatrix, ← map_one O.toSubring.subtype.mapMatrix, ← sub_eq_zero, ← map_sub,
    ← map_sub, w436783, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (residue_eq_zero_iff _).trans (w620971 d _)
theorem w654859 (γ : w207723 H O.toSubring) (d : v886995 O v) (h : g ∈ G H Λ ⊤) (c : w775528 O.toSubring v g 1) :
    ∃ a ∈ w938593 H Λ ⊤ (-1), ∃ t ∈ T H O.toSubring, ∃ a' ∈ w938593 H Λ ⊤ 1, g = a * t * a' ∧ w775528 O.toSubring v a 1 ∧
      w775528 O.toSubring v a' 1 := by
  obtain ⟨M, m, rfl⟩ := v011509.w036939 γ.d.two (γ.d.int h (w436783.1 (c.v825352 (w145921 d).mem (one_mem _))))
  obtain ⟨M', m', e⟩ := w086024 γ.d.tow161820 m
  rw [← w422235 d] at c
  obtain ⟨a, a1, t, t1, a', a2, rfl⟩ := γ.x.v382616 γ.d (residue _) (fun a b => w546576 (Λ := ⊤) γ.d.w739279 a b trivial)
    (w165530 γ.d.tow161820 m) e (w433694 m) (w433694 m') c
  rw [map_mul, map_mul] at c ⊢
  obtain ⟨f, -, f'⟩ := v584265 (γ.map (residue _)).d (one_mem _) w762015 (by rw [one_mul, mul_one, w551607]) (one_mem _)
    (w600969 _ γ.d.two a1) (w562119 _ (fun _ _ => trivial) t1) (w600969 _ γ.d.two a2) (by rw [one_mul, one_mul]; exact c.symm)
  exact ⟨_, w600969 _ γ.d.two a1, _, w562119 _ (fun a _ => a.2) t1, _, w600969 _ γ.d.two a2, rfl, (w422235 d).1 f.symm, (w422235 d).1 f'.symm⟩
end
variable (E : w193074 p ε K F) {a : K} {r : ℤ} {g g' : w427199 n K}
def w215264 : E.W.toSubring →+* E.O.toSubring := (E.ι.comp E.W.toSubring.subtype).codRestrict _ fun a => (E.int a).2 a.2
include E in
theorem v994369 : (0 : ℤ) < ε := Int.natCast_pos.2 E.w630540.2.2.2.2.2
theorem v176317 : Units.map E.ι E.ϖ = E.v ^ (ε : ℤ) := Units.ext (by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, E.w630540.2.2.2.1, ← map_natCast E.ι, ← E.w630540.2.2.1]; rfl)
theorem w012720 (s : ℤ) : E.ι (E.ϖ ^ s).1 = (E.v ^ (ε * s)).1 := by
  rw [_root_.zpow_mul, ← v176317, ← map_zpow]; rfl
theorem w341100 (q) : (H.w857491 q E.ϖ).map E.ι = H.w857491 ((ε : ℤ) • q) E.v := (w956639 E.ι q _).trans (by rw [v176317, w679642])
theorem val (h : a ≠ 0) : ∃ s : ℤ, (a ∈ E.W ↔ 0 ≤ s) ∧ ∀ r : ℤ, E.ι a * (E.v ^ r).1 ∈ E.O ↔ 0 ≤ ε * s + r := by
  obtain ⟨s, e, b, f⟩ := (w145921 E.w630540.1).fac (Units.mk0 a h)
  obtain rfl : a = (E.ϖ ^ s).1 * e := congrArg Units.val f
  refine ⟨s, (w626910 b).trans ((w145921 E.w630540.1).pow s), fun r => ?_⟩
  rw [map_mul, mul_right_comm, w012720, ← Units.val_mul, ← _root_.zpow_add]
  refine Iff.trans ⟨fun k => ?_, fun k => mul_mem k ((E.int e.1).2 b.1)⟩ ((w145921 E.w630540.2.1).pow _)
  have := mul_mem k ((E.int e⁻¹.1).2 b.2)
  rwa [mul_assoc, ← map_mul, e.mul_inv, map_one, mul_one] at this
theorem w437977 (h : E.ι a * (E.v ^ r).1 ∈ E.O) (k : r < ε) : a ∈ E.W := (eq_or_ne a 0).elim (· ▸ zero_mem _) fun z =>
  let ⟨_, b, c⟩ := val E z; b.2 (by_contra fun f => by nlinarith [(c r).1 h, v994369 E])
theorem w837645 (h : E.ι a * (E.v ^ r).1 ∈ E.O) (k : ¬(ε : ℤ) ∣ r) : E.ι a * (E.v ^ (r - 1)).1 ∈ E.O := by
  obtain rfl | z := eq_or_ne a 0
  · simp
  obtain ⟨s, -, c⟩ := val E z
  have : ε * s + r ≠ 0 := fun f => k ⟨-s, by linarith⟩
  exact (c _).2 (by have := (c r).1 h; omega)
theorem w353037 : g.map E.ι ∈ w794519 E.O.toSubring ↔ g ∈ w794519 E.W.toSubring := by
  rw [w436783, w436783]
  exact forall₂_congr fun i j => E.int _
variable (H ν) in
def w731930 : w427199 n K →* w427199 n F where
  toFun g := H.w857491 (-ν) E.v * g.map E.ι * H.w857491 ν E.v
  map_one' := by rw [Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, w573136]
  map_mul' a b := by simp only [Matrix.map_mul, mul_assoc, ← mul_assoc (H.w857491 ν E.v), w082909, one_mul]
theorem w284523 : w731930 H ν E g = H.w857491 (-ν) E.v * g.map E.ι * H.w857491 ν E.v := rfl
theorem w584312 (i j) : w731930 H ν E g i j = E.ι (g i j) * (E.v ^ (H.wt i ⬝ᵥ -ν + H.wt j ⬝ᵥ ν)).1 := w026891 _ _ _ i j
variable (γ : w207723 H E.W.toSubring)
include γ
theorem w763547 : w207723 H K := γ.map E.W.toSubring.subtype
theorem w443908 : w207723 H E.O.toSubring := γ.map (w215264 E)
theorem w983202 : w207723 H F := (w763547 E γ).map E.ι
theorem w714104 (h : g ∈ G H Λ ⊤) : g.map E.ι ∈ G H Λ ⊤ := w147120 _ (w763547 E γ).d.two (fun _ _ => trivial) h
theorem w907598 (h : g ∈ G H Λ E.W.toSubring) : g.map E.ι ∈ G H Λ E.O.toSubring := w147120 _ (w763547 E γ).d.two (fun a => (E.int a).2) h
theorem w835555 (h : g ∈ G H Λ ⊤) : w731930 H ν E g ∈ G H Λ ⊤ :=
  mul_mem (mul_mem (v011509.w202949 (w821735 _ _)) (w714104 E γ h)) (v011509.w202949 (w821735 _ _))
theorem w877210 {Ψ} (h : g ∈ U H ⊤ Ψ) : w731930 H ν E g ∈ U H ⊤ Ψ := w435332 (w600969 _ (w763547 E γ).d.two h)
theorem w284509 (i) : w731930 H ν E (x H i a) = x H i (E.ι a * (E.v ^ (H.wt i ⬝ᵥ -ν)).1) := by
  rw [w284523, show (x H i a).map E.ι = _ from w124579 E.ι (w763547 E γ).d.two i a, w382173, mul_assoc, w573136, mul_one, mul_comm]
variable (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε)
include hν
theorem v678372 (h : g ∈ G H Λ ⊤) (c : w775528 E.O.toSubring E.v (w731930 H ν E g) 1) : g ∈ G H Λ E.W.toSubring := by
  have r : w682062 H Λ 1 := w546576 γ.d.w739279
  obtain ⟨a, a1, t, t1, a', a2, e, c1, c2⟩ := w654859 (w443908 E γ) E.w630540.2.1 (w835555 E γ h) c
  refine γ.d.int h (w436783 (A := E.W.toSubring).1 ?_)
  obtain ⟨u, b, s, ⟨s1, w, s2, -⟩, u', b', rfl⟩ := (w763547 E γ).d.w948444 r.v480196 r h
  rw [map_mul, map_mul] at e
  obtain ⟨rfl, f, rfl⟩ := v584265 (w983202 E γ).d (w877210 E γ b) (w165530 (w983202 E γ).d.tow161820 (w835555 E γ s1)) (by
    have := v174850.w133764 (w := w) (g := w731930 H ν E s) (fun i j f => by rw [w584312, s2 i j f, map_zero, zero_mul]) 0
    rwa [map_zero] at this) (w877210 E γ b') a1 (w424739 t1) a2 e
  have k : ∀ {ρ u}, u ∈ w938593 H Λ ⊤ ρ → w775528 E.O.toSubring E.v (w731930 H ν E u) 1 → u ∈ w794519 E.W.toSubring := fun b c =>
    w436783.2 (γ.d.w754327 b fun i j z => by
      obtain rfl | d := eq_or_ne i j
      · exact (w336119 (w763547 E γ).d.tow161820 b i).symm ▸ one_mem _
      have := w436783.1 c i j
      rw [Matrix.smul_apply, Matrix.sub_apply, one_apply_ne d, sub_zero, w584312, smul_eq_mul, mul_comm, mul_assoc,
        ← Units.val_mul, ← _root_.zpow_sub_one] at this
      exact w437977 E this (by rw [z, zero_dotProduct, dotProduct_neg]; have := abs_le.1 (hν i); omega))
  refine mul_mem (mul_mem (k b c1) ((w353037 E).1 ?_)) (k b' c2)
  rw [show s.map E.ι = t by
    rw [← mul_one t, ← w082909 ν E.v, ← mul_assoc, w527531 (w424739 t1) (w821735 _ _), ← f, w284523]
    simp only [mul_assoc, w082909, mul_one]
    rw [← mul_assoc, w082909, one_mul]]
  exact w271482 (w443908 E γ) (v011509.w202949 (Λ := Λ) t1)
theorem v477196 (L : ∀ v, v ∈ Λ' ↔ v ∈ Λ ∧ (ε : ℤ) ∣ v ⬝ᵥ ν) (h : w613442 H Λ E.W.toSubring E.ϖ g 0)
    (c : w731930 H ν E g ∈ w794519 E.O.toSubring) : ∃ k ∈ G H Λ' E.W.toSubring, w775528 E.O.toSubring E.v (w731930 H ν E g) (k.map E.ι) := by
  have σ := γ.d.w739279
  have w513058 := (w763547 E γ).d.tow161820
  have w561207 := (w983202 E γ).d.tow161820
  have φ := w145921 E.w630540.2.1
  have ci : ∀ {k}, k ∈ G H Λ' E.W.toSubring → k.map E.ι ∈ w794519 E.O.toSubring := fun a => (w353037 E).2 (w271482 γ a)
  let J : Submonoid (w427199 n K) :=
    { carrier := {g | ∃ k ∈ G H Λ' E.W.toSubring, w775528 E.O.toSubring E.v (w731930 H ν E g) (k.map E.ι)}
      one_mem' := ⟨1, one_mem _, by rw [map_one, Matrix.map_one _ E.ι.map_zero E.ι.map_one]; exact .rfl⟩
      mul_mem' := fun ⟨k, a, b⟩ ⟨k', a', b'⟩ => ⟨_, mul_mem a a', by
        rw [map_mul, Matrix.map_mul]
        exact b.mul b' (b'.v825352 φ.mem (ci a')) (ci a)⟩ }
  have w955980 : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → E.ι a * (E.v ^ (H.wt i ⬝ᵥ -ν)).1 ∈ E.O → x H i a ∈ J := fun i a i0 w674330 b => by
    by_cases d : (ε : ℤ) ∣ H.wt i ⬝ᵥ -ν
    · obtain ⟨s, e⟩ := id d
      rw [e, ← w012720, ← map_mul] at b
      refine ⟨_, v011509.w808477 i0 ((L _).2 ⟨w674330, by rwa [dotProduct_neg, dvd_neg] at d⟩) ((E.int _).1 b), ?_⟩
      rw [w284509 E γ, e, ← w012720, ← map_mul, ← w124579 E.ι w513058.two]
      exact .rfl
    refine ⟨1, one_mem _, ?_⟩
    rw [w284509 E γ, Matrix.map_one _ E.ι.map_zero E.ι.map_one]
    refine w124579 E.O.toSubring.subtype (w443908 E γ).d.two i ⟨_, b⟩ ▸ (w422235 E.w630540.2.1).1 ?_
    rw [w124579 _ (w443908 E γ).d.two, (residue_eq_zero_iff (R := E.O.toSubring) _).2 ((w620971 E.w630540.2.1 _).2 (by
      have := w837645 E b d
      rwa [_root_.zpow_sub_one, Units.val_mul, ← mul_assoc, mul_comm] at this)), v757584]
  obtain ⟨u, u1, _, ⟨s, s0, j, w630743, w367541, rfl⟩, rfl⟩ := v738330 w513058 σ (Z := {z | ∃ s ∈ w247045 H Λ ⊤, ∃ j ∈ J, j ∈ U H ⊤ Λ ∧ z = s * j}) (by
    rintro i j hi w456038 e a _ ⟨s, ⟨s1, w, s2⟩, y, w223984, y2, rfl⟩
    obtain ⟨i', c, e1, p1, p2, w042049⟩ := s2.1.pass w513058 s1 hi w456038
    obtain ⟨j', -, e2, w087246, w105579, -⟩ := s2.1.pass w513058 s1 (w885192 e hi) (w532924 e w456038)
    have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
    rw [← mul_assoc, w042049]
    generalize c * a = a
    by_cases f : E.ι a * (E.v ^ (H.wt i' ⬝ᵥ -ν)).1 ∈ E.O
    · exact ⟨0, _, ⟨s, ⟨s1, w, s2⟩, _, mul_mem (w955980 _ _ p1 p2 f) w223984, mul_mem (v011509.w676317 p1 p2 trivial) y2, rfl⟩, by
        rw [v757584, one_mul, mul_assoc]⟩
    obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => f (by simp [z])
    obtain ⟨c, c1, c2⟩ := w469213 γ p1 p2 e'
    obtain ⟨s', r1, r2⟩ := c2 a
    refine ⟨s j j' * (c * a⁻¹.1), _, ⟨_, w247045.mul ⟨s1, w, s2⟩ r1, _, mul_mem (w955980 j' (c * a⁻¹.1) w087246 w105579 ?_) w223984,
      mul_mem (v011509.w676317 w087246 w105579 trivial) y2, rfl⟩, ?_⟩
    · rw [map_mul, mul_assoc, w964868 e', _root_.zpow_neg, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀,
        ← mul_inv]
      exact mul_mem ((E.int c).2 c1) ((E.O.mem_or_inv_mem _).resolve_left f)
    · rw [r2]
      simp only [← mul_assoc, s2.1.conj (w165530 w513058 s1) w087246 (show H.wt j = w (H.wt j') by rw [e2, w.apply_symm_apply])])
    (w546576 σ) ⟨1, w247045.tor (one_mem _), 1, one_mem _, one_mem _, (one_mul _).symm⟩ (by
      rintro t _ ⟨s, a, u, b, c, rfl⟩
      exact ⟨_, w247045.mul (w247045.tor (w954821 t)) a, u, b, c, (mul_assoc _ _ _).symm⟩) h.v509008
  obtain ⟨q, s, s1, w, s2, rfl⟩ := w112274 (w145921 E.w630540.1) γ s0
  obtain ⟨μ, hμ⟩ := v757872 w ν
  have hq := w837185 (w145921 E.w630540.1) γ ((w613442.w938593 u1).w061407 (((w613442.w857491 q).w351944 (.G s1)).w351944 (.U w367541))) h
  have e1 : w731930 H ν E (H.w857491 q E.ϖ * s) = H.w857491 (-ν + (ε : ℤ) • q + μ) E.v * s.map E.ι := by
    rw [w284523, Matrix.map_mul, w341100, ← mul_assoc, w571527, mul_assoc, v174850.w857491 (w := w) (g := s.map E.ι)
      (fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero) hμ, ← mul_assoc, w571527]
  obtain ⟨y, w223984, y2⟩ := w086024 w561207 (mul_mem (w907598 E γ s1) ((w443908 E γ).d.int (w835555 (ν := ν) E γ (w599672 w367541))
    (w436783.1 (w630743.elim fun _ a => a.2.v825352 φ.mem (ci a.1)))))
  obtain ⟨w747348, w583709⟩ := (w443908 E γ).d.w883604 (w877210 (ν := ν) E γ u1) (w821735 (-ν + (ε : ℤ) • q + μ) E.v) (w436783.1 (by
    have := mul_mem c (w271482 (w443908 E γ) w223984)
    rwa [map_mul, map_mul, e1, mul_assoc (H.w857491 _ _), ← mul_assoc, mul_assoc _ _ y, y2, mul_one] at this))
  have e2 := w465138 φ σ fun i => by
    have := v011509.w740360 (w443908 E γ).d.two (v011509.w202949 (Λ := Λ) w583709) i i
    rwa [w555103.w857491, diagonal_apply_eq] at this
  obtain ⟨s', w624511, w886459⟩ := w086024 w513058 s1
  obtain ⟨ω, w802905, w538570⟩ := w794718 (Λ' := Λ') σ (v994369 E) (sub_zero q ▸ hq) (fun i a => ⟨hν i, fun b => (L _).2 ⟨a, b⟩⟩) (μ := μ) (fun i _ => by
    obtain ⟨i', e, -⟩ := (s2.v308409 w886459).ex w513058 w624511 i
    rw [← w.apply_symm_apply (H.wt i), hμ, ← e]
    exact hν i') (by rw [eq_neg_of_add_eq_zero_right e2]; abel)
  obtain ⟨k, w456038, w', w475049, w303567⟩ := w762491 γ.x w802905
  obtain ⟨k', w824431, w353047⟩ := w086024 w513058 w456038
  refine (mul_mem ?_ (mul_mem ⟨s, ?_, by rw [e1, e2, w451870, one_mul]; exact .rfl⟩ w630743) : _ ∈ J)
  · obtain ⟨s, nd, -, hs⟩ := w566256 (H := H) (v836415 Λ 1 0)
    obtain ⟨a, ⟨a0, rfl⟩, -⟩ := w513058.v233583 (v674825 Λ) nd hs ((w340474 w513058).1 u1)
    refine w255173 fun i c => w955980 i _ (w123341 ((hs i).1 c)) ((hs i).1 c).1 (w545267 w561207 (w443908 E γ).d.tow161820 nd hs
      (a := fun i => E.ι (a i) * (E.v ^ (H.wt i ⬝ᵥ -ν)).1) (fun i c => by rw [a0 i c, map_zero, zero_mul]) ?_ i)
    have := v011509.w740360 (w443908 E γ).d.two (v011509.w828747 w747348)
    simpa only [w476069.F, map_list_prod, List.map_map, Function.comp_def, w284509 E γ] using this
  · rw [← one_mul s, ← mul_eq_one_comm.1 w353047, mul_assoc]
    exact mul_mem w824431 (w393722 (w292380 γ.x γ.d (ν := ν) (mul_mem (w393722 w456038 fun i a => ((L _).1 a).1) s1) fun a b f =>
      w475049.mul s2 a b fun z => f (by rw [z, AddEquiv.trans_apply, w303567, w538570, hμ])) fun i a =>
        (L _).2 ⟨a.1, (w844146.1 a).2 ▸ dvd_zero _⟩)
end w581521.w476069.w413174
