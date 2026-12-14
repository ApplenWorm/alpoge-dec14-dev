import P.M52378
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183.v441415
open Matrix w753068 w508236
open L (w954675 w605519 w846479)
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {v : Val K} {a h x y : w295602 n K} {i : ℤ} {c : ℕ} {r b : ℝ} {e : w427199 n K}
  {g u u' : GL (Fin n) K} {V : Submodule K (w295602 n K)}
variable [CharZero K]
theorem w852572 [w399838.T.Sc] (p1 : w581521.w608183.T.w703898) (dom : w581521.w608183.T.w390190) (un : w581521.w608183.T.w981869) (fin : w541723) (w902116 : w581521.w608183.T.w641763) (w217802 : w581521.w608183.T.w643235) (w770129 : w374916) : w581521.w608183.T.w316072 := by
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
