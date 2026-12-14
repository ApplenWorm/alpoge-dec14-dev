import P.M33250
import P.M85116
import P.M11888

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.v795747.w337283

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : v827334 k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem w620884 (Y : v827334 k K) (b c : Fin (Y.M + 1)) {r : K} (hr : r ∈ Y.w667821 b) :
    ∃ T : ℕ, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * r ∈ Y.w667821 c := by
  have hq : Y.x b / Y.x c ∈ Y.w667821 c := w834210 Y c b
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨1, fun e he => ?_⟩
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' he
    have hb := Y.x_ne b
    have hc := Y.x_ne c
    have : (Y.x b / Y.x c) ^ (e + 1) * (Y.x i / Y.x b) = (Y.x b / Y.x c) ^ e * (Y.x i / Y.x c) := by
      rw [pow_succ]
      field_simp
    rw [this]
    exact mul_mem (pow_mem hq e) (w834210 Y c i)
  | algebraMap r => exact ⟨0, fun e _ => mul_mem (pow_mem hq e) (Subalgebra.algebraMap_mem _ r)⟩
  | add x y _ _ hx hy =>
    obtain ⟨T1, h1⟩ := hx
    obtain ⟨w074002, h2⟩ := hy
    exact ⟨max T1 w074002, fun e he => by
      rw [mul_add]
      exact add_mem (h1 e (le_of_max_le_left he)) (h2 e (le_of_max_le_right he))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨T1, h1⟩ := hx
    obtain ⟨w074002, h2⟩ := hy
    refine ⟨T1 + w074002, fun e he => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
    have : (Y.x b / Y.x c) ^ (T1 + w074002 + m) * (x * y) =
        ((Y.x b / Y.x c) ^ (T1 + m) * x) * ((Y.x b / Y.x c) ^ w074002 * y) := by ring
    rw [this]
    exact mul_mem (h1 _ (by omega)) (h2 _ le_rfl)

private theorem w029828 {c : Fin (Y.M + 1)} {N : Submodule (Y.w667821 c) K} {r w : K}
    (hr : r ∈ Y.w667821 c) (hw : w ∈ N) : r * w ∈ N :=
  N.smul_mem ⟨r, hr⟩ hw

theorem w673342 (Y : v827334 k K) (b : Fin (Y.M + 1)) :
    IsNoetherianRing (Y.w667821 b) := by
  have : Algebra.FiniteType k (Y.w667821 b) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, rfl⟩)
  exact Algebra.FiniteType.isNoetherianRing k _

theorem w177741 (b : Fin (Y.M + 1)) : (w685838 Y₀ Y g d (b₀ b) b).FG :=
  Submodule.fg_span (Set.finite_range _)

theorem w505389 (hS : w192698 Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ w ∈ w685838 Y₀ Y g d (b₀ b) b,
      ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ w685838 Y₀ Y g d (b₀ c) c := by
  intro w hw
  have hq : Y.x b / Y.x c ∈ Y.w667821 c := w834210 Y c b
  set ρ : K := (Y₀.x (b₀ c) / Y₀.x (b₀ b)) ^ d with w782590
  have hρ : ρ ∈ Y.w667821 b := hS.w188066 b (pow_mem (w834210 Y₀ (b₀ b) (b₀ c)) d)
  have hgen : ∀ l, w926546 Y₀ g d (b₀ b) l = ρ * w926546 Y₀ g d (b₀ c) l := by
    intro l
    have h1 := Y₀.x_ne (b₀ b)
    have h2 := Y₀.x_ne (b₀ c)
    simp only [w926546, w782590, div_pow]
    field_simp
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨T, hT⟩ := w620884 Y b c hρ
    refine ⟨T, ?_⟩
    rw [hgen, smul_eq_mul, ← mul_assoc]
    exact w029828 (hT T le_rfl) (Submodule.subset_span ⟨l, rfl⟩)
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e1, h1⟩ := hx
    obtain ⟨e2, h2⟩ := hy
    refine ⟨e1 + e2, ?_⟩
    have : (Y.x b / Y.x c) ^ (e1 + e2) • (x + y) =
        (Y.x b / Y.x c) ^ e2 * ((Y.x b / Y.x c) ^ e1 • x) +
          (Y.x b / Y.x c) ^ e1 * ((Y.x b / Y.x c) ^ e2 • y) := by
      simp only [smul_eq_mul]; ring
    rw [this]
    exact add_mem (w029828 (pow_mem hq _) h1) (w029828 (pow_mem hq _) h2)
  | smul a x _ hx =>
    obtain ⟨e, he⟩ := hx
    obtain ⟨T, hT⟩ := w620884 Y b c a.2
    refine ⟨e + T, ?_⟩
    have : (Y.x b / Y.x c) ^ (e + T) • (a • x) =
        ((Y.x b / Y.x c) ^ T * (a : K)) * ((Y.x b / Y.x c) ^ e • x) := by
      simp only [smul_eq_mul, Subalgebra.smul_def]; ring
    rw [this]
    exact w029828 (hT T le_rfl) he

private theorem w131464 {ι : Type*} (S : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ S, ∃ T, ∀ e, T ≤ e → P i e) : ∃ T, ∀ i ∈ S, ∀ e, T ≤ e → P i e := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S _ ih =>
    obtain ⟨T1, h1⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨w074002, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨max T1 w074002, fun i hi e he => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h1 e (le_of_max_le_left he)
    · exact h2 i hi e (le_of_max_le_right he)

private theorem v932705 {ι M : Type} [Finite ι] [AddCommGroup M] {b : Fin (Y.M + 1)}
    [Module (Y.w667821 b) M] (N : Submodule (Y.w667821 b) M) (φ : M →ₗ[Y.w667821 b] (ι → K))
    (hφ : Function.Injective φ) (hN : ∀ w ∈ N, ∀ i, φ w i ∈ Y.w667821 b) : N.FG := by
  have := w673342 Y b
  let ψ : (ι → Y.w667821 b) →ₗ[Y.w667821 b] (ι → K) :=
    LinearMap.pi fun i => Algebra.linearMap (Y.w667821 b) K ∘ₗ LinearMap.proj i
  have hfg : (LinearMap.range ψ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.finite_def.mp inferInstance).map ψ
  have := isNoetherian_of_fg_of_noetherian _ hfg
  refine Submodule.fg_of_fg_map_injective φ hφ (isNoetherian_submodule.mp this _ ?_)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨fun i => ⟨φ w i, hN w hw i⟩, funext fun i => rfl⟩

private theorem w530728 {b : Fin (Y.M + 1)} {J : Submodule (Y.w667821 b) K} {w : w849910 k K} :
    w ∈ w714957 Y b J ↔ (∀ a ∈ Y.w667821 b, w.1 a ∈ Y.w667821 b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.w667821 b := Iff.rfl

private theorem w696093 {b : Fin (Y.M + 1)} {N : Submodule (Y.w667821 b) (w849910 k K)}
    {ω : Module.Dual K (w849910 k K)} : ω ∈ w865887 Y b N ↔ ∀ w ∈ N, ω w ∈ Y.w667821 b := Iff.rfl

private def w490204 (Y : v827334 k K) (b : Fin (Y.M + 1)) :
    w849910 k K →ₗ[Y.w667821 b] (Option (Fin (Y.M + 1)) → K) where
  toFun w o := o.elim (w.2 + w.1 (Y.x b) / Y.x b) fun i => w.1 (Y.x i / Y.x b)
  map_add' w w' := by
    funext o
    cases o with
    | none => simp [add_div]; ring
    | some i => simp
  map_smul' a w := by
    funext o
    cases o with
    | none => simp [Subalgebra.smul_def]; ring
    | some i => simp [Subalgebra.smul_def]

private theorem w957892 (Y : v827334 k K) (b : Fin (Y.M + 1)) :
    Function.Injective (w490204 Y b) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h1 : ∀ i, w.1 (Y.x i / Y.x b) = 0 := fun i => congrFun hw (some i)
  have hA : Set.EqOn w.1 0 (Y.w667821 b : Set K) :=
    Derivation.eqOn_adjoin (D1 := w.1) (D2 := 0) (s := Set.range fun i => Y.x i / Y.x b)
      (by rintro _ ⟨i, rfl⟩; simpa using h1 i)
  have hD : w.1 = 0 := by
    have := w554757.w131587 Y b
    ext y
    obtain ⟨x, t, -, rfl⟩ := IsFractionRing.div_surjective (A := Y.w667821 b) y
    have hx : w.1 (x : K) = 0 := by simpa using hA x.2
    have ht : w.1 (t : K) = 0 := by simpa using hA t.2
    simp [Derivation.leibniz_div, hx, ht]
  have h2 : w.2 + w.1 (Y.x b) / Y.x b = 0 := congrFun hw none
  rw [hD] at h2
  simp only [Derivation.zero_apply, zero_div, add_zero] at h2
  exact Prod.ext hD h2

theorem w969509 (b : Fin (Y.M + 1)) : (w553713 Y₀ Y g d b₀ b).FG := by
  refine v932705 _ (w490204 Y b) (w957892 Y b) fun w hw o => ?_
  obtain ⟨hA, -, hE⟩ := w530728.mp hw
  cases o with
  | none => exact hE
  | some i => exact hA _ (w834210 Y b i)

theorem w214550 (hS : w192698 Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ w ∈ w553713 Y₀ Y g d b₀ b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ w553713 Y₀ Y g d b₀ c := by
  intro w hw
  obtain ⟨hA, w513829, hE⟩ := w530728.mp hw
  have hb := Y.x_ne b
  have hc := Y.x_ne c
  have hq : Y.x b / Y.x c ∈ Y.w667821 c := w834210 Y c b
  have hα : Y.x c / Y.x b ∈ Y.w667821 b := w834210 Y b c
  set D := w.1 with w134855
  have w204339 : ∀ i ∈ (Finset.univ : Finset (Fin (Y.M + 1))), ∃ T, ∀ e, T ≤ e →
      (Y.x b / Y.x c) ^ e * D (Y.x i / Y.x c) ∈ Y.w667821 c := by
    intro i _
    have hi := w834210 Y b i
    obtain ⟨T1, h1⟩ := w620884 Y b c (mul_mem hi (hA _ hα))
    obtain ⟨w074002, h2⟩ := w620884 Y b c (hA _ hi)
    refine ⟨max T1 w074002, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * D (Y.x i / Y.x c) = (Y.x b / Y.x c) ^ (e + 1) * D (Y.x i / Y.x b) -
        (Y.x b / Y.x c) ^ (e + 2) * ((Y.x i / Y.x b) * D (Y.x c / Y.x b)) := by
      rw [pow_add _ e 1, pow_add _ e 2]
      generalize (Y.x b / Y.x c) ^ e = P
      simp only [Derivation.leibniz_div, smul_eq_mul]
      field_simp
      ring
    rw [this]
    exact sub_mem (h2 _ (by omega)) (h1 _ (by omega))
  set ρ : K := (Y₀.x (b₀ c) / Y₀.x (b₀ b)) ^ d with w782590
  have hρ : ρ ∈ Y.w667821 b := hS.w188066 b (pow_mem (w834210 Y₀ (b₀ b) (b₀ c)) d)
  have w694965 : ρ⁻¹ ∈ Y.w667821 c := by
    rw [w782590, ← inv_pow, inv_div]
    exact hS.w188066 c (pow_mem (w834210 Y₀ (b₀ c) (b₀ b)) d)
  have hgen : ∀ l, w926546 Y₀ g d (b₀ c) l = w926546 Y₀ g d (b₀ b) l / ρ := by
    intro l
    have := Y₀.x_ne (b₀ b)
    have := Y₀.x_ne (b₀ c)
    simp only [w926546, w782590, div_pow]
    field_simp
  have w452393 : ρ ≠ 0 := pow_ne_zero _ (div_ne_zero (Y₀.x_ne _) (Y₀.x_ne _))
  have w789401 : ∀ l ∈ (Finset.univ : Finset (Fin s)), ∃ T, ∀ e, T ≤ e →
      (Y.x b / Y.x c) ^ e * D (w926546 Y₀ g d (b₀ c) l) ∈ w685838 Y₀ Y g d (b₀ c) c := by
    intro l _
    have hfb : w926546 Y₀ g d (b₀ b) l ∈ w685838 Y₀ Y g d (b₀ b) b :=
      Submodule.subset_span ⟨l, rfl⟩
    have hfc : w926546 Y₀ g d (b₀ c) l ∈ w685838 Y₀ Y g d (b₀ c) c :=
      Submodule.subset_span ⟨l, rfl⟩
    obtain ⟨e1, he1⟩ := w505389 hS b c _ (w513829 _ hfb)
    obtain ⟨T, hT⟩ := w620884 Y b c (hA _ hρ)
    refine ⟨max e1 T, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * D (w926546 Y₀ g d (b₀ c) l) =
        ρ⁻¹ * ((Y.x b / Y.x c) ^ (e - e1) *
          ((Y.x b / Y.x c) ^ e1 • D (w926546 Y₀ g d (b₀ b) l))) -
        ((Y.x b / Y.x c) ^ e * D ρ * ρ⁻¹) * w926546 Y₀ g d (b₀ c) l := by
      rw [smul_eq_mul, ← mul_assoc ((Y.x b / Y.x c) ^ (e - e1)), ← pow_add,
        Nat.sub_add_cancel (le_of_max_le_left he), hgen, Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    rw [this]
    exact sub_mem (w029828 w694965 (w029828 (pow_mem hq _) he1))
      (w029828 (mul_mem (hT e (le_of_max_le_right he)) w694965) hfc)
  have w077243 : ∃ T, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x c) / Y.x c) ∈ Y.w667821 c := by
    obtain ⟨T1, h1⟩ := w620884 Y b c hE
    obtain ⟨w074002, h2⟩ := w620884 Y b c (hA _ hα)
    refine ⟨max T1 w074002, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x c) / Y.x c) =
        (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x b) / Y.x b) +
          (Y.x b / Y.x c) ^ (e + 1) * D (Y.x c / Y.x b) := by
      rw [pow_add _ e 1]
      generalize (Y.x b / Y.x c) ^ e = P
      simp only [Derivation.leibniz_div, smul_eq_mul]
      field_simp
      ring
    rw [this]
    exact add_mem (h1 _ (le_of_max_le_left he)) (h2 _ (by omega))
  obtain ⟨w878625, w146135⟩ := w131464 _ _ w204339
  obtain ⟨w442759, w703352⟩ := w131464 _ _ w789401
  obtain ⟨w753229, w807069⟩ := w077243
  obtain ⟨E, w129952, w374189, w355375⟩ : ∃ E, w878625 ≤ E ∧ w442759 ≤ E ∧ w753229 ≤ E :=
    ⟨max w878625 (max w442759 w753229), by omega, by omega, by omega⟩
  have w539986 : ∀ a ∈ Y.w667821 c, (Y.x b / Y.x c) ^ E * D a ∈ Y.w667821 c := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact w146135 i (Finset.mem_univ _) E w129952
    | algebraMap r => simp
    | add x y _ _ hx hy =>
      rw [map_add, mul_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      have : (Y.x b / Y.x c) ^ E * D (x * y) =
          x * ((Y.x b / Y.x c) ^ E * D y) + y * ((Y.x b / Y.x c) ^ E * D x) := by
        rw [Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      rw [this]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  have w380577 : ∀ h ∈ w685838 Y₀ Y g d (b₀ c) c,
      (Y.x b / Y.x c) ^ E * D h ∈ w685838 Y₀ Y g d (b₀ c) c := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact w703352 l (Finset.mem_univ _) E w374189
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, mul_add]
      exact add_mem hx hy
    | smul r x hx' hx =>
      have : (Y.x b / Y.x c) ^ E * D (r • x) =
          (r : K) * ((Y.x b / Y.x c) ^ E * D x) + ((Y.x b / Y.x c) ^ E * D r) * x := by
        rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      rw [this]
      exact add_mem (w029828 r.2 hx) (w029828 (w539986 _ r.2) hx')
  refine ⟨E, w530728.mpr ⟨fun a ha => ?_, fun h hh => ?_, ?_⟩⟩
  · simpa only [Prod.smul_fst, Derivation.smul_apply, smul_eq_mul] using w539986 a ha
  · simpa only [Prod.smul_fst, Derivation.smul_apply, smul_eq_mul] using w380577 h hh
  · simp only [Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul]
    rw [mul_div_assoc, ← mul_add]
    exact w807069 E w355375

theorem w082921 [CharZero k] (hS : w192698 Y₀ Y g d n b₀) (b : Fin (Y.M + 1)) :
    (w334086 Y₀ Y g d b₀ b).FG := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Y.w667821 b)
  obtain ⟨z, a, l, hloc⟩ := hS.w391324 b ⟨m, hm.isPrime⟩ hm
  obtain ⟨D, v, -, -, -, -, ht, -⟩ :=
    w887870 hS.trdeg hloc
  choose t w846707 ht using ht
  have htne : ∀ j, (t j : K) ≠ 0 := fun j h => w846707 j (by
    rw [show t j = 0 from Subtype.ext h]
    exact Submodule.zero_mem _)
  let φ : Module.Dual K (w849910 k K) →ₗ[Y.w667821 b] (Fin (n + 1) → K) :=
    { toFun := fun ω j => ω ((t j : K) • v j)
      map_add' := fun ω ω' => by funext j; simp [mul_add]
      map_smul' := fun r ω => by funext j; simp [Subalgebra.smul_def, mul_left_comm] }
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro ω hω
    refine v.ext fun j => ?_
    have h := congrFun hω j
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, Pi.zero_apply] at h
    simpa [htne j] using h
  exact v932705 _ φ hφ fun ω hω j => (w696093.mp hω) _ (ht j)

theorem w865589 (hS : w192698 Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ ω ∈ w334086 Y₀ Y g d b₀ b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • ω ∈ w334086 Y₀ Y g d b₀ c := by
  intro ω hω
  have hb := Y.x_ne b
  have hc := Y.x_ne c
  have hq : Y.x b / Y.x c ∈ Y.w667821 c := w834210 Y c b
  have key : ∀ w ∈ w553713 Y₀ Y g d b₀ c,
      ∃ T, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * ω w ∈ Y.w667821 c := by
    intro w hw
    obtain ⟨e1, he1⟩ := w214550 hS c b w hw
    have ha : (Y.x c / Y.x b) ^ e1 * ω w ∈ Y.w667821 b := by
      simpa [map_smul] using (w696093.mp hω) _ he1
    obtain ⟨T, hT⟩ := w620884 Y b c ha
    refine ⟨T, fun e he => ?_⟩
    have h := hT (e + e1) (by omega)
    have : (Y.x b / Y.x c) ^ (e + e1) * ((Y.x c / Y.x b) ^ e1 * ω w) =
        (Y.x b / Y.x c) ^ e * ω w := by
      rw [pow_add, mul_assoc, ← mul_assoc ((Y.x b / Y.x c) ^ e1), ← mul_pow,
        div_mul_div_cancel₀ hc, div_self hb, one_pow, one_mul]
    rwa [this] at h
  obtain ⟨G, hG⟩ := w969509 (Y₀ := Y₀) (g := g) (d := d) (b₀ := b₀) c
  obtain ⟨T, hT⟩ := w131464 G
    (fun w e => (Y.x b / Y.x c) ^ e * ω w ∈ Y.w667821 c)
    fun w hw => key w (hG ▸ Submodule.subset_span hw)
  refine ⟨T, w696093.mpr fun w hw => ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul]
  rw [← hG] at hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact hT x hx T le_rfl
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, mul_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, map_smul, smul_eq_mul, mul_left_comm]
    exact mul_mem r.2 hx

end w439130.w772194.v795747.w337283
