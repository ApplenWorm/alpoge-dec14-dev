import P.M12222
import P.M27992

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.v441415
open Matrix w753068 w508236
open L (w954675 w605519 w846479)

theorem v498322 {Γ α : Type} [Group Γ] (P : Subgroup Γ) (φ : Γ → α) {N : ℕ} (h : (Set.range φ).encard ≤ N)
    (q : ∀ g g', φ g = φ g' → g⁻¹ * g' ∈ P) : P.index ≠ 0 ∧ P.index ≤ N := by
  have f : Function.Injective fun x : Γ ⧸ P => (⟨φ x.out, _, rfl⟩ : Set.range φ) := fun x y e => by
    rw [← x.out_eq, ← y.out_eq]; exact QuotientGroup.eq.2 (q _ _ (congrArg Subtype.val e))
  have a := Set.finite_of_encard_le_coe h
  have := a.to_subtype
  have := Finite.of_injective _ f
  rw [← a.cast_ncard_eq, Nat.cast_le, ← Nat.card_coe_set_eq] at h
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ f).trans h⟩
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {v : Val K} {a h x y : w295602 n K} {i : ℤ} {c : ℕ} {r b : ℝ} {e : w427199 n K}
  {g u u' : GL (Fin n) K} {V : Submodule K (w295602 n K)}
theorem w938762 (p : x ∈ lo L h 0) (q : y ∈ lo L h i) : ad L K x *ᵥ y ∈ lo L h i :=
  v164742 ((lo L h i).comap (ad L K x).mulVecLin) (fun j l y q => show ad L K x *ᵥ y ∈ lo L h i by
    rw [w605519]
    exact neg_mem (v164742 ((lo L h i).comap (ad L K y).mulVecLin) (fun k l' x p => w535509 (by omega) (w421579.w497292 q p)) p)) q
theorem w136914 (g : GL (Fin n) K) (y : w295602 n K) : g⁻¹.1 *ᵥ g.1 *ᵥ y = y := by rw [mulVec_mulVec, g.inv_mul, one_mulVec]
theorem w554971 (g : GL (Fin n) K) (y : w295602 n K) : g.1 *ᵥ g⁻¹.1 *ᵥ y = y := w136914 g⁻¹ y
theorem v665522 (g u : GL (Fin n) K) (y : w295602 n K) : (g * u).1 *ᵥ y = g.1 *ᵥ u.1 *ᵥ y := (mulVec_mulVec _ _ _).symm
theorem w992549 (m : g ∈ G L K) : g.1 *ᵥ y ∈ wt L (g.1 *ᵥ h) i ↔ y ∈ wt L h i :=
  ⟨fun p => by simpa only [w136914] using w421579.w311310 ((w421579.w306240.1 (inv_mem m)).1 _) p, w421579.w311310 ((w421579.w306240.1 m).1 h)⟩
theorem w793139 (m : g ∈ G L K) : g.1 *ᵥ y ∈ lo L (g.1 *ᵥ h) i ↔ y ∈ lo L h i :=
  ⟨fun p => by simpa only [w136914] using w396320 ((w421579.w306240.1 (inv_mem m)).1 _) p, w396320 ((w421579.w306240.1 m).1 h)⟩
theorem w217415 (m : g ∈ G L K) (z : w873665 L c h) : w873665 L c (g.1 *ᵥ h) := top_unique fun y _ => w554971 g y ▸
  w421579.w800385 z (g.1 *ᵥ · ∈ ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ h) i) (by simp) (fun x y p q => by
    simpa only [mulVec_add] using add_mem p q) (fun j l y p => le_biSup (wt L _) l ((w992549 m).2 p)) _
theorem w915675 (z : w873665 L c h) : w873665 L c (-h) := top_unique fun y _ => w421579.w800385 z (· ∈ ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (-h) i)
  (zero_mem _) (fun _ _ => add_mem) (fun j l y p => le_biSup (wt L _) (show -j ∈ Set.Icc (-c : ℤ) c from ⟨neg_le_neg l.2, neg_le.1 l.1⟩)
    (w719129.2 (by rw [w846479, neg_mulVec, w719129.1 p, Int.cast_neg, neg_smul]))) y
theorem w202291 (p : 0 ≤ r) (m : g ∈ w943703 L v r) {s : ℝ} (q : 0 ≤ s) (w : v080436 v s x) : v080436 v s (g.1 *ᵥ x) ∧ v080436 v (r * s) (x - g.1 *ᵥ x) := by
  obtain ⟨-, m1, w066881⟩ := (w820644.w492113 p).1 m
  refine ⟨one_mul s ▸ m1.1.v821038 w one_pos.le q, ?_⟩
  have := (w820644.w612345 w066881).v821038 w p q
  rwa [neg_sub, sub_mulVec, one_mulVec] at this
def w598796 (L : w148367 n) (V : Submodule K (w295602 n K)) : Subgroup (GL (Fin n) K) := G L K ⊓ Submonoid.units ⟨⟨{g | ∀ y ∈ V, g *ᵥ y ∈ V},
  fun a b y m => by rw [← mulVec_mulVec]; exact a _ (b y m)⟩, fun y m => by rwa [one_mulVec]⟩
variable [CharZero K]
theorem w747348 (ok : v364617 L v c b) : 1 ≤ b ∧ (w825663 L K).det ≠ 0 ∧ ∀ k, v364617 L v c (b ^ (k + 1)) := by
  have p := v.ν.nonneg ((2 * c).factorial * (w825663 L K).det)
  have : v.ν ((2 * c).factorial * (w825663 L K).det) ≤ 1 := w421579.w265827 ((isIntegral_natCast _).mul
    (IsIntegral.det fun _ _ => isIntegral_intCast _))
  have o : 1 ≤ b := ok.2.trans (mul_le_of_le_one_right (le_of_not_gt fun w => by nlinarith [ok.2]) this)
  exact ⟨o, fun z => by have := ok.2; rw [z, mul_zero, map_zero, mul_zero] at this; exact this.not_gt one_pos, fun k =>
    ⟨ok.1, ok.2.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ o k.succ_ne_zero) p)⟩⟩
theorem w626683 (p : w265173 L v c V (-a) r u) (q : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0) : ∀ y ∈ lo L h i, u.1 *ᵥ y ∈ lo L h i := by
  obtain ⟨s, -, rfl, p⟩ := p
  refine List.prod_induction (fun u : GL (Fin n) K => ∀ y ∈ lo L h i, u.1 *ᵥ y ∈ lo L h i) (fun g u a b y m => by
    rw [v665522]; exact a _ (b y m)) (fun y m => by rwa [Units.val_one, one_mulVec]) fun g m y w => ?_
  obtain ⟨x, m, -, -, e⟩ := p g m
  rw [e, IsNilpotent.exp, sum_mulVec]
  have : ∀ k, (ad L K x ^ k) *ᵥ y ∈ lo L h i := fun k => by
    induction k with
    | zero => rwa [pow_zero, one_mulVec]
    | succ k t => rw [pow_succ', ← mulVec_mulVec]; exact w938762 (q x m.1 (neg_neg a ▸ m.2)) t
  exact sum_mem fun k _ => by rw [smul_mulVec]; exact Submodule.smul_of_tower_mem _ _ (this k)

omit [CharZero K] in
theorem w397731 (w293545 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0) (s : g ∈ w598796 L V) (p : y ∈ V) (q : y ∈ wt L (g.1 *ᵥ a) 0) :
    ad L K (g.1 *ᵥ h) *ᵥ y = 0 := by
  rw [← w554971 g y, w992549 s.1] at q
  have := w719129.1 ((w992549 s.1).2 (w293545 (g⁻¹.1 *ᵥ y) (s.2.2 y p) q))
  rwa [w554971, Int.cast_zero, zero_smul] at this
variable (L v V a h r) in
def w589179 (u u' : GL (Fin n) K) : Prop := u ∈ w943703 L v r ∧ u * u' ∈ w598796 L V ∧ ∀ m ∈ w598796 L V, m.1 *ᵥ a = a →
  ∀ i y, (u' * m).1 *ᵥ y ∈ lo L (m.1 *ᵥ h) i ↔ y ∈ lo L h i
theorem w983981 (w293545 : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0) (p : w265173 L v c V (-a) b u) (p' : w265173 L v c V (-a) b u⁻¹) (s : g ∈ w598796 L V)
    (f : g.1 *ᵥ a = a) : (u * g).1 *ᵥ y ∈ lo L (g.1 *ᵥ h) i ↔ y ∈ lo L h i := by
  have q : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L (g.1 *ᵥ h) 0 := fun y p q => by
    rw [← w554971 g y, ← f, w793139 s.1] at q
    rw [← w554971 g y, w793139 s.1]
    exact w293545 _ (s.2.2 y p) q
  rw [v665522, ← w793139 (y := y) s.1]
  exact ⟨fun w => by simpa only [w136914] using w626683 p' q _ w, w626683 p q _⟩
theorem rel (fin : w541723) (d : (w825663 L K).det ≠ 0) (w575353 : 0 < r) (z : w873665 L c h) (hV : h ∈ V) (ha : h ∈ wt L a 0)
    (w293545 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0) {𝒜 : Subgroup (GL (Fin n) K)} (is : 𝒜 ≤ w943703 L v 1) (sV : 𝒜 ≤ w598796 L V)
    (Q : ∀ g : 𝒜, ∃ u u', w589179 L v a h r V u u' ∧ g.1.1 *ᵥ a = (u * u').1 *ᵥ a) :
    (w646443 L v h r).relIndex 𝒜 ≠ 0 ∧ (w646443 L v h r).relIndex 𝒜 ≤ (2 * c + 1) ^ n := by
  choose w w' p q using Q
  have s : ∀ g : 𝒜, (w g * w' g)⁻¹ * g ∈ w598796 L V ∧ ((w g * w' g)⁻¹ * g).1 *ᵥ a = a := fun g =>
    ⟨mul_mem (inv_mem (p g).2.1) (sV g.2), by rw [v665522, q, w136914]⟩
  have f : ∀ g g' : 𝒜, ((w g * w' g)⁻¹ * g).1 *ᵥ h = ((w g' * w' g')⁻¹ * g').1 *ᵥ h → w779333 v 1 (g.1⁻¹ * g').1 ∧ ∀ i, ∀ x ∈ lo L h i,
      ∀ s, 0 ≤ s → v080436 v s x → ∃ y ∈ lo L h i, v080436 v s y ∧ v080436 v (|r| * s) ((g.1⁻¹ * g').1 *ᵥ x - y) := fun g g' e =>
    ⟨(is (g⁻¹ * g').2).2.1.1, fun i x m t t0 l => by
      have a1 := w202291 w575353.le (mul_mem (p g).1 (inv_mem (p g').1)) t0 (w202291 one_pos.le (is g'.2) t0 l).1
      have a2 := fun y t t0 l => (w202291 (x := y) (s := t) one_pos.le (is (inv_mem g.2)) t0 l).1
      refine ⟨_, ((p g).2.2 _ (s g).1 (s g).2 i _).1 ?_, a2 _ _ t0 a1.1, ?_⟩
      · rw [e, ← v665522, ← v665522, ← v665522, show w' g * ((w g * w' g)⁻¹ * g) * g.1⁻¹ * (w g * (w g')⁻¹) * g' =
          w' g' * ((w g' * w' g')⁻¹ * g') by group]
        exact ((p g').2.2 _ (s g').1 (s g').2 i _).2 m
      · rw [abs_of_pos w575353, v665522, ← mulVec_sub]
        exact a2 _ _ (by positivity) a1.2⟩
  refine v498322 _ (fun g : 𝒜 => ((w g * w' g)⁻¹ * g).1 *ᵥ h) (fin n L K c _ d ?_) fun g g' e => ⟨f g g' e, f g' g e.symm⟩
  rintro _ ⟨g, rfl⟩
  refine ⟨w217415 (s g).1.1 z, ?_⟩
  rintro _ ⟨g', rfl⟩
  refine w397731 w293545 (s g).1 ((s g').1.2.1 h hV) ?_
  rw [(s g).2]
  exact (congrArg (fun a => _ ∈ wt L a 0) (s g').2).mp ((w992549 (s g').1.1).2 ha)

theorem w455305 (p1 : w703898) (dom : w390190) (un : w981869) (fin : w541723) (w902116 : w641763) (w217802 : w643235) (w770129 : w374916) : w316072 := by
  intro n n'
  obtain ⟨c₁, p1⟩ := p1 n n'
  obtain ⟨c₂, dom⟩ := dom n
  obtain ⟨c₃, w902116⟩ := w902116 n n'
  refine ⟨c₁ + c₂ + c₃, fun c hc => ?_⟩
  obtain ⟨C₁, p1⟩ := p1 c (by omega)
  obtain ⟨C₃, w902116⟩ := w902116 c (by omega)
  obtain ⟨C₄, un⟩ := un c
  obtain ⟨_, w217802⟩ := w217802 c
  refine ⟨(C₁ + C₃ + 1) * C₄ * c + C₁, fun L L' K _ _ T T' R R' v b e e' ψ pd μ t z o i j l => ?_⟩
  obtain ⟨w277002, d, ok⟩ := w747348 pd.ok.1
  have w857491 : ∀ {k k'}, k ≤ k' → b ^ k ≤ b ^ k' := pow_le_pow_right₀ w277002
  obtain ⟨a, r, sp, w575353, rc, ⟨a', w204830, Q⟩, w272274⟩ := p1 L L' K T T' R R' v b e e' ψ pd i j ((w857491 (Nat.le_add_left _ _)).trans_lt l)
  have la := w502688 ((w902116 L L' K T T' R R' v b e e' ψ pd).2.2 a sp.1 sp.2.2.2.1) (w857491 (k' := C₁ + C₃ + 1) (by omega))
  replace un := un n L K v _ (ok (C₁ + C₃)) (LinearMap.range e.mulVecLin)
  replace w217802 := (w217802 n L K v b pd.ok.1).1
  have w942729 := pd.w603763.1.1
  obtain ⟨h, x, E, F, B, w504903, w293545⟩ := dom c (by omega) L K T R e μ a d w942729 pd.w603763.2.1 t z o sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1
  have hy := (w770129 n n' L L' K T' R' e e' ψ d (w747348 pd.ok.2).2.1 pd.w603763.1 pd.w603763.2.2).2.2
  replace hy : w947202 R' e := ⟨w942729, pd.w603763.2.2, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩
  clear p1 w902116 dom
  have w575652 : ∀ y, y ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ y = y := fun y =>
    ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, w942729.1], fun m => ⟨y, m⟩⟩
  generalize LinearMap.range e.mulVecLin = V at *
  have sub : Lie.Sub L V := fun x p y q => (w575652 _).2 (w059037 w942729 ((w575652 x).1 p) ((w575652 y).1 q))
  have w828161 := (w575652 a).2 sp.2.2.1
  have hV := (w575652 h).2 w504903.w.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (b ^ (C₁ + C₃ + 1)) ^ C₄ * r := ⟨_, rfl⟩
  have w873201 : 0 < ρ := by rw [hρ]; positivity
  have w755656 : ρ ^ c * v.ν (ψ i j) ≤ b ^ ((C₁ + C₃ + 1) * C₄ * c + C₁) := by
    rw [hρ, mul_pow, mul_assoc, pow_add _ _ C₁, pow_mul, pow_mul]; gcongr
  have w288486 : ρ ≤ 1 := by
    by_contra! w
    exact (w755656.trans_lt l).not_ge (le_mul_of_one_le_left (v.ν.nonneg _) (one_le_pow₀ w.le))
  have d0 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0 := fun y p q => (w293545 0 y q ((w575652 y).1 p)).1 rfl
  have d1 : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0 := fun y p q => (w575652 y).1 p ▸ v164742 ((lo L h 0).comap e.mulVecLin)
    (fun k l y q => (w293545 k _ (w421579.w311310 (w942729.2.2.1 a sp.2.2.1).symm q) (by rw [mulVec_mulVec, w942729.1])).2 (by omega)) q
  have key : ∀ u u', w265173 L v c V a r u → w265173 L v c V (-a) (b ^ C₁) u' → w589179 L v a h ρ V u u' := fun u u' p p' => by
    have U := (un a r sp.2.2.2.1 la sub w828161 w575353.le ((le_mul_of_one_le_left w575353.le (one_le_pow₀ (one_le_pow₀ w277002))).trans
      (hρ.ge.trans (w288486.trans (one_le_pow₀ w277002))))).2
    have U' := (un (-a) _ (w915675 sp.2.2.2.1) (fun k => (v.ν.map_neg _).trans_le (la k)) sub (neg_mem w828161) (by positivity)
      (w857491 (k := C₁) (by omega))).2
    have w : ∀ u, w265173 L v c V a r u → w779333 v 1 u.1 := fun u p => by
      simpa using (w277820 (U u p).2.1 (hρ.ge.trans w288486)).add w770000
    exact ⟨(w820644.w492113 w873201.le).2 ⟨w217802 (U u p).1, ⟨w u p, w _ (U u p).2.2.1⟩, hρ ▸ (U u p).2.1⟩, mul_mem ⟨w217802 (U u p).1,
      fun y m => (U u p).2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U _ (U u p).2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩ ⟨w217802 (U' u' p').1,
      fun y m => (U' u' p').2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U' _ (U' u' p').2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩,
      fun m s f i y => w983981 d1 p' (U' u' p').2.2.1 s f⟩
  clear un
  obtain ⟨u, u', p, p', rfl⟩ := Q
  obtain ⟨w456038, w475049, w303567⟩ := key u u' p p'
  replace w303567 := w303567 1 (one_mem _) (one_mulVec a)
  simp only [mul_one, Units.val_one, one_mulVec] at w303567
  have w766643 := (w575652 _).1 (w475049.2.1 h hV)
  have w824431 : ∀ i y, u.1 *ᵥ y ∈ lo L ((u * u').1 *ᵥ h) i ↔ y ∈ lo L h i := fun i y => by
    rw [← w554971 u' y, ← v665522, w793139 w475049.1, w303567]
  refine ⟨h, x, E, F, (u * u').1 *ᵥ h, B, ρ, ⟨w504903.ty, w504903.mem, v509008 R' T' (R'.dec _).1 fun k o => (o ?_).elim, w766643,
    fun z => w504903.w.2.2.1 (by rw [← w136914 (u * u') h, z, mulVec_zero]), w217415 w475049.1 w504903.w.2.2.2⟩, w873201, w755656, fun i =>
    ⟨fun y m s p q => ⟨_, (w824431 i _).1 ((w554971 u y).symm ▸ m), w202291 w873201.le (inv_mem w456038) p q⟩,
      fun y m s p q => ⟨_, (w824431 i y).2 m, w202291 w873201.le w456038 p q⟩⟩, ⟨a, sp⟩, fun 𝒜 is => ?_⟩
  · have w := hy.w022064 w766643 o
    have := v180813 R' (w908345 R' k) k ((u * u').1 *ᵥ h)
    rw [w605519, w397731 (y := R'.c k) d0 w475049 ((w575652 _).2 (w059037 w942729 w (hy.w571971 k w).1)) (w579066 R' w204830 (w908345 R' k)), neg_zero, mulVec_zero, v224196, eq_comm,
      smul_eq_zero] at this
    exact this.resolve_left two_ne_zero
  have : ∀ g ∈ 𝒜, ∀ y ∈ V, g.1 *ᵥ y ∈ V := fun g m y p => (w575652 _).2 (by
    rw [mulVec_mulVec, w421579.w524466.1 (is.1 m).2, ← mulVec_mulVec, (w575652 y).1 p])
  exact rel fin d w873201 w504903.w.2.2.2 hV (w579066 R sp.1 w504903.mem.1) d0 (fun g m => (is.1 m).1) (fun g m => ⟨(is.1 m).1.1, this g m, this _ (inv_mem m)⟩)
    fun g => let ⟨u, u', p, p', q⟩ := w272274 𝒜 is g g.2; ⟨u, u', key u u' p p', q⟩
end w581521.w608183.v441415
