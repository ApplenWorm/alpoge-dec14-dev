import P.M63157
import P.M21490

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix w581521.L w581521.w209888 w581521.E.w344946 w581521.Top.U Module Filter Topology w581521.w234091
open w581521.E.w590302 hiding w600122 w101144
open scoped w581521.E.w590302
open E (w870640 v419327 w625294 v734540)
variable {l : ℕ} [Fact l.Prime] {n m r : ℕ} {L : w148367 n}
abbrev w954871 (l : ℕ) [Fact l.Prime] (A : w892880 m n ℤ) : w892880 m n ℚ_[l] := A.map Int.cast
def w642718 (x : ℕ → w892880 m n ℤ) (a : w892880 m n ℚ_[l]) : Prop := Tendsto (fun j => w954871 l (x j)) atTop (𝓝 a)
theorem v023688 (j : ℕ) : 0 < l ^ j := pow_pos (Fact.out : l.Prime).pos j
theorem w392289 (A : w892880 m n ℤ) (B : w892880 n r ℤ) : w954871 l (A * B) = w954871 l A * w954871 l B := Matrix.map_mul (f := Int.castRingHom ℚ_[l])
theorem w460459 : w954871 l (1 : w427199 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w112189 (A : w892880 m n ℤ) : w246276 ℚ_[l] (A.map (Int.cast : ℤ → ℚ)) = w954871 l A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w117744 (A : w892880 m n ℤ) (i j) : ‖w954871 l A i j‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one _ _
theorem w577697 {j : ℕ} {A B : w892880 m n ℤ} : w217210 (l ^ j) A B ↔ ∀ p q, ‖(w954871 l A - w954871 l B) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  forall₂_congr fun p q => by
    rw [show (w954871 l A - w954871 l B) p q = ((A - B) p q : ℤ) from (Int.cast_sub _ _).symm, Nat.cast_pow]
    refine ⟨fun ⟨c, e⟩ => ?_, w269440⟩
    rw [e, Int.cast_mul, norm_mul, Int.cast_pow, norm_pow, Int.cast_natCast]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_intCast_le_one _ _)
variable {x x' : ℕ → w892880 m n ℤ} {a b : w892880 m n ℚ_[l]}
theorem w536605 {f : ℕ → w892880 m n ℚ_[l]} (h : Tendsto f atTop (𝓝 a)) (p q) : Tendsto (fun j => f j p q) atTop (𝓝 (a p q)) :=
  tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) q
theorem v274435 {K : Type} [NormedField K] {f : ℕ → w892880 m n K} {g : ℕ → w892880 n r K} {a : w892880 m n K} {b : w892880 n r K} (h : Tendsto f atTop (𝓝 a))
    (h' : Tendsto g atTop (𝓝 b)) : Tendsto (fun j => f j * g j) atTop (𝓝 (a * b)) :=
  tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => by
    simp only [Matrix.mul_apply]
    exact tendsto_finset_sum _ fun i _ =>
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) i).mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h' i) q)
theorem w737719 {K : Type} [NormedField K] {f : ℕ → w892880 m n K} {a : w892880 m n K} (h : Tendsto f atTop (𝓝 a)) (v : w295602 n K) :
    Tendsto (fun j => f j *ᵥ v) atTop (𝓝 (a *ᵥ v)) :=
  tendsto_pi_nhds.2 fun p => by
    simp only [mulVec, dotProduct]
    exact tendsto_finset_sum _ fun i _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) i).mul_const _
theorem w642718.const (A : w892880 m n ℤ) : w642718 (fun _ => A) (w954871 l A) := tendsto_const_nhds
theorem w642718.mul {y : ℕ → w892880 n r ℤ} {c : w892880 n r ℚ_[l]} (h : w642718 x a) (h' : w642718 y c) : w642718 (fun j => x j * y j) (a * c) :=
  (v274435 h h').congr fun _ => (w392289 _ _).symm
theorem w642718.eq (h : w642718 x a) (h' : w642718 x' b) (c : ∀ j, w217210 (l ^ j) (x j) (x' j)) : a = b := sub_eq_zero.1 (Matrix.ext fun p q =>
  norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' (w536605 (h.sub h') p q).norm w022064 fun j => w577697.1 (c j) p q))
theorem w642718.w305471 (h : w642718 x a) {A : w892880 m n ℤ} {j : ℕ} (c : ∀ i ≥ j, w217210 (l ^ j) (x i) A) (p q) :
    ‖(a - w954871 l A) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  le_of_tendsto (w536605 (h.sub_const _) p q).norm (eventually_atTop.2 ⟨j, fun i u => w577697.1 (c i u) p q⟩)
theorem w642718.w236842 (h : w642718 x a) (p q) : ‖a p q‖ ≤ 1 := le_of_tendsto' (w536605 h p q).norm fun _ => w117744 _ p q
theorem w711710 (c : ∀ j, w217210 (l ^ j) (x j) (x (j + 1))) : ∃ a : w892880 m n ℚ_[l], w642718 x a := by
  choose a e using fun p q => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ 1 (v385814 (l := l))
    (f := fun j => w954871 l (x j) p q) fun j => by rw [dist_eq_norm, one_mul]; exact w577697.1 (c j) p q)
  exact ⟨Matrix.of a, tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 (e p)⟩
theorem w085030 (c : ∀ j, w217210 (l ^ j) (x j) (x (j + 1))) (j : ℕ) : ∀ i ≥ j, w217210 (l ^ j) (x i) (x j) := fun i u => by
  induction i, u using Nat.le_induction with
  | base => exact w608540
  | succ i u ih => exact w917721 (w125699 (w825642 (pow_dvd_pow l u) (c i))) ih
theorem v654344 {K : Type} [NormedField K] : Continuous (ad L K) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
theorem w642718.v080706 {x : ℕ → w427199 n ℤ} {g : w427199 n ℚ_[l]} (h : w642718 x g)
    (c : ∀ j a, w217210 (l ^ j) (x j * ad L ℤ a) (ad L ℤ (x j *ᵥ a) * x j)) : w954675 L g := fun y => by
  have e : ∀ i, g * w447472 L ℚ_[l] (Pi.single i 1) = w447472 L ℚ_[l] (g *ᵥ Pi.single i 1) * g := fun i => by
    have s : Int.castRingHom ℚ_[l] ∘ Pi.single i 1 = Pi.single i 1 :=
      funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]
    have := (h.mul (.const _)).eq (w642718.mul (a := ad L ℚ_[l] (g *ᵥ Pi.single i 1)) (((v654344.tendsto _).comp (w737719 h _)).congr fun j =>
      ((w600122 (Int.castRingHom ℚ_[l]) (x j *ᵥ Pi.single i 1)).trans (by rw [w101144, s]; rfl)).symm) h) fun j => c j (Pi.single i 1)
    rwa [show w954871 l (ad L ℤ (Pi.single i 1)) = _ from w600122 (Int.castRingHom ℚ_[l]) (Pi.single i 1), s] at this
  rw [w945512, w945512, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem w899188 {K : Type} [NormedField K] (V : Submodule K (w295602 n K)) : IsClosed (V : Set (w295602 n K)) := by
  rw [show (V : Set (w295602 n K)) = ⋂ φ ∈ V.dualAnnihilator, φ ⁻¹' {0} from Set.ext fun v => by
    rw [Set.mem_iInter₂]; exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V v).symm]
  exact isClosed_biInter fun φ _ => isClosed_singleton.preimage φ.continuous_on_pi
theorem w628583 {K : Type} [NormedField K] {V : Submodule K (w295602 n K)} {t : ℕ → K} {g : ℕ → w427199 n K} {A : w427199 n K}
    (h : Tendsto (fun j => t j • (g j - 1)) atTop (𝓝 A)) {v : w295602 n K} (k : ∀ j, g j *ᵥ v - v ∈ V) : A *ᵥ v ∈ V :=
  (w899188 V).mem_of_tendsto (w737719 h v) (.of_forall fun j => by
    rw [smul_mulVec, sub_mulVec, one_mulVec]; exact V.smul_mem _ (k j))

section
variable {g s s' : w427199 n ℚ_[l]} {a v : w295602 n ℚ_[l]} {V : w579530 n ℚ_[l]}
theorem w042736 (h : w435135 L g a) (k : ∀ v ∈ V, g *ᵥ v ∈ V) : a ∈ w831843 L V := w842896.2 fun v u => h.elim fun _ h => w628583 h.2 fun j =>
  sub_mem (w990904 (S := {g}) (fun _ e => e ▸ k) (pow_mem (Algebra.self_mem_adjoin_singleton _ g) _) v u) u
theorem w276812 (h : w435135 L g a) (k : g *ᵥ v = v) : ad L ℚ_[l] a *ᵥ v = 0 :=
  h.elim fun _ h => w628583 (V := ⊥) h.2 fun j => sub_eq_zero.2 (w786718 k _)
theorem w557363 (h : w435135 L g a) (p : w954675 L s) (i : s * s' = 1) : w435135 L (s * g * s') (s *ᵥ a) := h.imp fun m h => ⟨h.1, by
  rw [p.w819044 i]
  refine (v274435 (v274435 tendsto_const_nhds h.2) tendsto_const_nhds).congr fun j => ?_
  rw [w833109 i (mul_eq_one_comm.1 i), mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, i]⟩
theorem w814998 {k : ℕ} (z : 0 < k) (h : w435135 L (g ^ k) a) : w435135 L g a :=
  h.elim fun m h => ⟨k * m, Nat.mul_pos z h.1, by simpa only [← pow_mul, mul_assoc] using h.2⟩
theorem w785871 {L₁ : w148367 m} {J} (p : J ∈ w715738 L₁) {φ : w892880 n m ℚ_[l]} {ψ : w892880 m n ℚ_[l]} (i : ψ * φ = 1) {g₁ : w427199 m ℚ_[l]} (q : w954675 L₁ g₁) (e : g * φ = φ * g₁)
    (h : w435135 L g a) : ∃ a₁, w435135 L₁ g₁ a₁ ∧ ad L ℚ_[l] a * φ = φ * ad L₁ ℚ_[l] a₁ := by
  obtain ⟨k, z, h⟩ := h
  have e1 : ∀ (t : ℚ_[l]) j, t • (g ^ j - 1) * φ = φ * t • (g₁ ^ j - 1) := fun t j => by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    congr 2
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have h1 := (v274435 h (tendsto_const_nhds (x := φ))).congr fun j => e1 _ _
  have h2 := (v274435 (tendsto_const_nhds (x := ψ)) h1).congr fun j => (Matrix.mul_assoc _ _ _).symm.trans (by rw [i, Matrix.one_mul])
  obtain ⟨a₁, e2⟩ := E.w541783.w107538 p _ _ _ (fun j => ⟨pow_ne_zero j w702372, by
    rw [smul_inv_smul₀ (pow_ne_zero j w702372), add_sub_cancel]; exact w011938 q _⟩) w978236 h2
  rw [e2] at h2
  exact ⟨a₁, ⟨k, z, h2⟩, tendsto_nhds_unique h1 (v274435 tendsto_const_nhds h2)⟩
theorem w743056 (p : w954675 L g) (i : s * g = 1) (b : w732326 1 g) (b' : w732326 1 s) : w490593 L g :=
  ⟨⟨.of_mul_eq_one _ (mul_eq_one_comm.1 i), p⟩, b, by rwa [inv_eq_left_inv i]⟩
theorem w996636 {j : ℕ} (h : ∀ p q, ‖(g - 1) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ (j + 2)) : w625294 (l : ℝ)⁻¹ g 1 := fun p q =>
  (h p q).trans_lt ((pow_lt_self_of_lt_one₀ w575353 v385814 (by omega)).trans_eq Padic.norm_p)
end

variable {D : w063846} {C : D.v410370} {k k' : w870640} {y y' : w295602 D.n ℝ} {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ} {g g' : w427199 D.n ℚ_[l]}
theorem w412079 (h : C.w180751 σ y y' u) : ∃ g : w427199 D.n ℚ_[l], w977758 u g :=
  w711710 fun j => (C.wf _ _ _ _ h).2.2.2.1 _ _ (v023688 _) (pow_dvd_pow l j.le_succ)
theorem w266240 (h : C.w180751 σ y y' u) (t : w977758 u g) {j N : ℕ} (z : 0 < N) (d : l ^ j ∣ N) {A} (c : w217210 N (u N) A) (p q) :
    ‖(g - w954871 l A) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  have w := (C.wf _ _ _ _ h).2.2.2.1
  w642718.w305471 t (fun i e => w917721 (w125699 (w _ _ (v023688 i) (pow_dvd_pow l e))) (w917721 (w _ _ z d) (w825642 d c))) p q
theorem v231779 (h : C.w180751 σ y y u) (i : ℕ) : C.w180751 (σ ^ (i + 1)) y y fun N => u N ^ (i + 1) := by
  induction i with
  | zero => simpa using h
  | succ i ih => simp only [pow_succ _ (i + 1)]; exact C.mul _ _ _ _ _ _ _ h ih
variable (l C k y) in
def w611110 : Set (w427199 D.n ℚ_[l]) := {g | ∃ u, v419327 C k y u ∧ w977758 u g}
theorem w849469 (h : y ∈ D.X) : 1 ∈ w611110 l C k y := ⟨fun _ => 1, ⟨_, fun _ _ => rfl, (C.one y h y _).2 ⟨1, one_mem _,
  ((congrArg (· *ᵥ y) w533388).trans (one_mulVec y)).symm, fun _ _ => w608540⟩⟩, w460459 (l := l) ▸ w642718.const 1⟩
theorem w726993 (h : g ∈ w611110 l C k y) (h' : g' ∈ w611110 l C k y) : g * g' ∈ w611110 l C k y := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := h
  obtain ⟨u', ⟨σ', a', b'⟩, c'⟩ := h'
  exact ⟨_, ⟨_, fun z w => (congrArg σ (a' z w)).trans (a z w), C.mul _ _ _ _ _ _ _ b' b⟩, w642718.mul c c'⟩
theorem w881235 (h : g ∈ w611110 l C k y) : ∃ g' ∈ w611110 l C k y, g' * g = 1 := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := h
  obtain ⟨u', b', e⟩ := C.inv _ _ _ _ b
  obtain ⟨g', c'⟩ := w412079 (l := l) b'
  exact ⟨g', ⟨u', ⟨_, fun z w => σ.symm_apply_eq.2 (a z w).symm, b'⟩, c'⟩,
    ((w642718.mul c' c).eq (.const 1) fun j => e _ (v023688 j)).trans w460459⟩
theorem w628522 (h : g ∈ w611110 l C k y) : w954675 D.L g :=
  let ⟨_, ⟨_, _, b⟩, c⟩ := h
  w642718.v080706 c fun j a => ((C.wf _ _ _ _ b).2.2.2.2 _ (v023688 j) a).1
theorem w098861 (h : g ∈ w611110 l C k y) : w490593 D.L g :=
  let ⟨_, ⟨_, _, c'⟩, i⟩ := w881235 h
  w743056 (w628522 h) i (w642718.w236842 h.choose_spec.2) (w642718.w236842 c')
theorem w960100 (e : k ≤ k') (h : g ∈ w611110 l C k' y) : g ∈ w611110 l C k y :=
  let ⟨u, ⟨σ, a, b⟩, c⟩ := h
  ⟨u, ⟨σ, fun z w => a z (e w), b⟩, c⟩
theorem w024047 (f : FiniteDimensional ℚ k') (h : g ∈ w611110 l C k y) : ∃ m, 0 < m ∧ g ^ m ∈ w611110 l C k' y := by
  obtain ⟨u, ⟨σ, -, b⟩, c⟩ := h
  obtain ⟨i, j, d, e⟩ : ∃ i j : ℕ, i < j ∧ ∀ z ∈ k', (σ ^ i) z = (σ ^ j) z := by
    obtain ⟨i, j, d, e⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => (σ ^ i).toRingHom.toRatAlgHom.comp k'.val
    have e' : ∀ z ∈ k', (σ ^ i) z = (σ ^ j) z := fun z w => DFunLike.congr_fun e ⟨z, w⟩
    exact d.lt_or_gt.elim (fun d => ⟨i, j, d, e'⟩) fun d => ⟨j, i, d, fun z w => (e' z w).symm⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt d
  refine ⟨m + 1, m.succ_pos, _, ⟨_, fun z w => (σ ^ i).injective ?_, v231779 b m⟩, ?_⟩
  · rw [e z w, add_assoc, pow_add σ i]; rfl
  · clear d e
    induction m with
    | zero => simpa using c
    | succ m ih => simp only [pow_succ _ (m + 1)]; exact w642718.mul ih c
theorem w674028 {ω : w427199 D.n ℚ} (h : ω ∈ W.w137743 D) : ∃ (d : ℕ) (z : w427199 D.n ℤ), 0 < d ∧ w234091.w277309 z = (d : ℚ) • ω ∧
    ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z := by
  obtain ⟨d, z, -, p, e, -⟩ := w106430 ω ω
  refine ⟨d, z, p, e, fun x => Matrix.map_injective (Int.castRingHom ℚ).injective_int ?_⟩
  simp only [Matrix.map_mul, w600122]
  rw [show z.map (Int.castRingHom ℚ) = _ from e, smul_mul_assoc, mul_smul_comm, h]
theorem w082931 {x : ℕ → w427199 D.n ℤ} (c : w642718 x g) (h : ∀ z : w427199 D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ j, w217210 (l ^ j) (x j * z) (z * x j)) : w900565 D g := fun ω w => by
  obtain ⟨d, z, p, e, q⟩ := w674028 w
  have := (c.mul (.const z)).eq ((w642718.const z).mul c) (h z q)
  rw [← w112189, show z.map _ = _ from e, show w246276 ℚ_[l] _ = _ from w315169 _ ω, smul_mul_assoc, mul_smul_comm] at this
  exact smul_right_injective _ (by simpa using p.ne') this
theorem w329786 (w317680 : w001289) (h : g ∈ w611110 l C k y) : w900565 D g :=
  let ⟨_, ⟨_, _, b⟩, c⟩ := h
  w082931 c fun z q j => w317680 D C _ _ _ _ b z q _ (v023688 j)
theorem w642718.on (h : w642718 x a) (h' : w642718 x' b) {U : w508236 n} (c : ∀ A, w684624 A ∈ U → ∀ j i, ((l ^ j : ℕ) : ℤ) ∣ (x j *ᵥ A - x' j *ᵥ A) i)
    {t : w295602 n ℚ} (m : t ∈ U) : a *ᵥ w827376 t = b *ᵥ w827376 t := by
  obtain ⟨d, A, -, p, e1, -⟩ := w404253 t t
  have e2 : (fun i => (A i : ℚ_[l])) = (d : ℚ_[l]) • w827376 t := funext fun i => by
    simpa [w684624, w827376] using congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun e1 i)
  have := (h.mul (.const (replicateCol (Fin 1) A))).eq (h'.mul (.const (replicateCol (Fin 1) A))) fun j i _ =>
    c A (e1 ▸ U.smul_mem _ m) j i
  have w694113 : (a *ᵥ fun i => (A i : ℚ_[l])) = b *ᵥ fun i => (A i : ℚ_[l]) := funext fun i => congrFun₂ this i 0
  rw [e2, mulVec_smul, mulVec_smul] at w694113
  exact smul_right_injective _ (by simpa using p.ne') w694113
theorem w903446 (t1 : w700457) (h : g ∈ w611110 l C k y) {U : w508236 D.n} (e : ∀ t ∈ U, w776185 D y t) {t : w295602 D.n ℚ} (m : t ∈ U) :
    g *ᵥ w827376 t = w827376 t := by
  obtain ⟨u, ⟨σ, -, b⟩, c⟩ := h
  have := w642718.on c (.const 1) (fun A q j i => by rw [one_mulVec]; exact t1 D C σ y u b A (e _ q) _ i (v023688 j)) m
  rwa [w460459, one_mulVec] at this
theorem w951448 {V : w579530 D.n ℚ_[l]} (h : ∀ ω ∈ W.w137743 D, ∀ g ∈ w611110 l C k y, ∀ a, w435135 D.L g a → v734540 ω *ᵥ a ∈ V) : v056009 l C k y ≤ V :=
  Submodule.span_le.2 fun _ ⟨ω, w, u, g, a, p, q, s, e⟩ => e ▸ h ω w g ⟨u, p, q⟩ a s
theorem v426890 {ω a} (w : ω ∈ W.w137743 D) (h : g ∈ w611110 l C k y) (s : w435135 D.L g a) : v734540 ω *ᵥ a ∈ v056009 l C k y :=
  let ⟨u, p, q⟩ := h
  Submodule.subset_span ⟨ω, w, u, g, a, p, q, s, rfl⟩
theorem lie_mem' {a} (h : g ∈ w611110 l C k y) (s : w435135 D.L g a) : a ∈ v056009 l C k y := by
  have := v426890 (w327887.1 (one_mem (v325187 D.L ℚ))) h s
  rwa [show v734540 1 = 1 from w568596, one_mulVec] at this
theorem w233919 {ω} (w : ω ∈ W.w137743 D) : ∀ a ∈ v056009 l C k y, v734540 ω *ᵥ a ∈ v056009 l C k y :=
  w951448 (V := (v056009 l C k y).comap (v734540 ω).mulVecLin) fun ω' w' g h a s => by
    have := v426890 (w327887.1 (mul_mem (w327887.2 w) (w327887.2 w'))) h s
    rwa [show v734540 _ = _ from w675402 _ _, ← mulVec_mulVec] at this
theorem w045378 (w317680 : w001289) (h : g ∈ w611110 l C k y) : ∀ a ∈ v056009 l C k y, g *ᵥ a ∈ v056009 l C k y :=
  w951448 (V := (v056009 l C k y).comap g.mulVecLin) fun ω w g₁ h₁ a s => by
    obtain ⟨g', m, i⟩ := w881235 h
    have := v426890 w (w726993 (w726993 h h₁) m) (w557363 s (w628522 h) (mul_eq_one_comm.1 i))
    rwa [mulVec_mulVec, ← w329786 w317680 h ω w, ← mulVec_mulVec] at this
theorem v534860 (w317680 : w001289) : v056009 l C k y ≤ w831843 D.L (v056009 l C k y) := w951448 fun ω w g h a s => w842896.2 fun b m => by
  rw [show ad D.L _ (v734540 ω *ᵥ a) *ᵥ b = _ from w741582 (w413334 (w327887.2 w)) a b]
  exact w842896.1 (w042736 s (w045378 w317680 h)) _ (w233919 w b m)
theorem w476388 (w553964 : w938007) (f : FiniteDimensional ℚ k') : v056009 l C k y ≤ v056009 l C k' y := w951448 fun ω w g h a s => by
  obtain ⟨m, z, h'⟩ := w024047 f h
  obtain ⟨a', s'⟩ := (w553964 _ D.L l _ ⟨_, D.mem⟩ (w098861 h')).1
  obtain ⟨q, -, rfl⟩ := ((w553964 _ D.L l _ ⟨_, D.mem⟩ (w098861 h)).2 a' (w814998 z s')).2.1 a s
  rw [mulVec_smul]
  exact Submodule.smul_mem _ _ (v426890 w h' s')
theorem w226874 {j : ℕ} (h : ∀ u, v419327 C k y u → ∃ N, 0 < N ∧ l ^ j ∣ N ∧ w217210 N (u N) 1) (m : g ∈ w611110 l C k y) (p q) :
    ‖(g - 1) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := m
  obtain ⟨N, z, d, e⟩ := h u ⟨σ, a, b⟩
  exact w460459 (l := l) ▸ w266240 b c z d e p q

omit [Fact l.Prime]
theorem w445133 (h : C.w231743 k y) (l : k ≤ k') (f : FiniteDimensional ℚ k') : C.w231743 k' y :=
  ⟨h.1, f, l h.2.2.1, fun i j => l (h.2.2.2 i j)⟩
theorem w671160 {η η' : ℝ} (h : C.v489348 k y η) (e : η ≤ η') : C.v489348 k y η' :=
  ⟨h.1.trans e, h.2.imp fun _ h => ⟨h.1, fun i => ⟨(h.2 i).1, (h.2 i).2.1, fun σ => ((h.2 i).2.2 σ).trans (Real.exp_le_exp.2 e)⟩⟩⟩
theorem w302272 (h : C.w231743 k y) : ∃ η, C.v489348 k y η := by
  obtain ⟨j, a : C.θ 3 y j ≠ 0⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h.1)
  have := h.2.1
  choose m c z e using fun i => E.w032595.w483998 (x := C.θ 3 y i / C.θ 3 y j)
    ((Algebra.IsAlgebraic.isAlgebraic (⟨_, h.2.2.2 i j⟩ : k)).algHom k.val)
  have M0 : ((∏ i, m i : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => z i)
  refine ⟨‖((∏ i, m i : ℤ) : ℂ)‖ + ∑ i, c i, by positivity, (∏ i, m i : ℤ) / C.θ 3 y j, div_ne_zero M0 a, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine ⟨mul_mem (intCast_mem k _) (h.2.2.2 i j), ?_, fun σ => ?_⟩
  · obtain ⟨d, e1⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [e1, mul_comm (m i), Int.cast_mul, mul_assoc]
    exact (isIntegral_algebraMap (x := d)).mul (e i).1
  · have e1 := (e i).2 σ
    rw [map_mul, norm_mul, map_intCast] at e1 ⊢
    rw [Real.exp_add]
    refine mul_le_mul ((le_add_of_nonneg_right one_pos.le).trans (Real.add_one_le_exp _)) (((le_mul_of_one_le_left (norm_nonneg _) ?_).trans
      e1).trans (Real.exp_le_exp.2 (Nat.cast_le.2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))))
      (norm_nonneg _) (Real.exp_pos _).le
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (z i)
theorem w893910 {M : ℕ} {γ : w473129 D.n} (m : γ ∈ D.w499190 M) (h : y ∈ D.X) : v089970 γ y ∈ D.X :=
  (((w229411 D M).1 γ).1 m).1.2.le ⟨y, h, rfl⟩
theorem w312557 {γ : w473129 D.n} (m : γ ∈ D.w499190 3) (h : C.w231743 k y) {η} (h' : C.v489348 k y η) :
    C.w231743 k (v089970 γ y) ∧ C.v489348 k (v089970 γ y) η := by
  obtain ⟨s, z, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y h.1 _ (w893910 m h.1)).2 ⟨γ, m, rfl⟩
  obtain ⟨p, t, z', q⟩ := h'
  refine ⟨⟨w893910 m h.1, h.2.1, h.2.2.1, fun i j => ?_⟩, p, t / s, div_ne_zero z' z, fun i => ?_⟩
  · rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ z]
    exact h.2.2.2 i j
  · rw [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ z]
    exact q i
end w581521.E7
