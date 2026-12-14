import P.M88712
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.v011509
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R] {Λ : v574918 l} {A : Subring R} {Ψ w306442 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : w427199 n R}

open IsLocalRing
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ}
variable (O ϖ) in
structure w931262 : Prop where
  mem : ϖ.1 ∈ O.toSubring
  pow : ∀ r : ℤ, (ϖ ^ r).1 ∈ O.toSubring ↔ 0 ≤ r
  fac : ∀ a : Kˣ, ∃ r : ℤ, ∃ ε ∈ O.toSubring.toSubmonoid.units, a = ϖ ^ r * ε
theorem w145921 (d : v886995 O ϖ) : w931262 O ϖ := by
  obtain ⟨w962180, h, e⟩ := d
  have nu : ¬IsUnit (⟨ϖ.1, h⟩ : O) := (mem_maximalIdeal _).1 (e ▸ Ideal.mem_span_singleton_self _)
  have f : ∀ a : Kˣ, a.1 ∈ O → ∃ r : ℤ, ∃ ε ∈ O.toSubring.toSubmonoid.units, a = ϖ ^ r * ε := fun a ha => by
    obtain ⟨r, b, w747348, w583709⟩ := WfDvdMonoid.max_power_factor' (a₀ := (⟨a.1, ha⟩ : O)) (fun z => a.ne_zero (congrArg Subtype.val z)) nu
    obtain ⟨ε, rfl⟩ := notMem_maximalIdeal.1 (show b ∉ maximalIdeal O by rw [e, Ideal.mem_span_singleton]; exact w747348)
    exact ⟨r, Units.map O.subtype.toMonoidHom ε, ⟨ε.1.2, ε⁻¹.1.2⟩, Units.ext (by simpa using congrArg Subtype.val w583709)⟩
  refine ⟨h, fun r => w904076 (A := O.toSubring) h fun z => nu (IsUnit.of_mul_eq_one ⟨_, z⟩ (Subtype.ext ϖ.mul_inv)),
    fun a => (O.mem_or_inv_mem a.1).elim (f a) fun ha => ?_⟩
  obtain ⟨r, ε, p, q⟩ := f a⁻¹ (by rwa [Units.val_inv_eq_inv_val])
  exact ⟨-r, ε⁻¹, inv_mem p, by rw [_root_.zpow_neg, ← mul_inv, ← q, inv_inv]⟩
theorem w931262.bound (φ : w931262 O ϖ) (g : w427199 n K) : ∃ B : ℤ, ∀ a b, ((ϖ ^ B).1 • g) a b ∈ O.toSubring := by
  have : ∀ z : K, ∃ r : ℤ, ∀ B, r ≤ B → (ϖ ^ B).1 * z ∈ O.toSubring := fun z => by
    by_cases h : z = 0
    · exact ⟨0, fun _ _ => by rw [h, mul_zero]; exact zero_mem _⟩
    obtain ⟨z, rfl⟩ := isUnit_iff_ne_zero.2 h
    obtain ⟨r, ε, p, rfl⟩ := φ.fac z
    exact ⟨-r, fun B q => by
      rw [Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; exact mul_mem ((φ.pow _).2 (by omega)) p.1⟩
  choose r hr using this
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin n × Fin n => r (g p.1 p.2)
  exact ⟨B, fun a b => hr _ B (hB (a, b))⟩
theorem v489398 (c : w129986 H i j m ν) (s : Fin l → ℤ) : 2 * ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ s = (∑ a, (H.wt a ⬝ᵥ ν) ^ 2) * H.wt i ⬝ᵥ s := by
  simp only [dotProduct.eq_1 _ s, Finset.mul_sum _ _ (_ ⬝ᵥ ν), ← mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, ← mul_assoc, c.form, mul_assoc]
theorem w008415 (c : w129986 H i j m ν) : 0 < ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 := by
  have := Finset.single_le_sum (fun a _ => sq_nonneg (H.wt a ⬝ᵥ ν)) (Finset.mem_univ i)
  rw [c.two] at this; omega
theorem box (σ : Std H) {B : ℤ} (h : ∀ a, 0 ≤ B + H.wt a ⬝ᵥ ν) : ν ∈ Set.Icc (fun _ => -B) fun _ => B := by
  have : ∀ k, -B ≤ ν k ∧ ν k ≤ B := fun k => by
    obtain ⟨i, hi⟩ := σ.base.1 k
    obtain ⟨j, e⟩ := w224517 σ i
    have p := h i
    have q := h j
    rw [w964868 e] at q
    rw [hi, single_dotProduct] at p q
    omega
  exact ⟨fun k => (this k).1, fun k => (this k).2⟩
theorem w653124 (γ : w161820 H R) (h : g ∈ w938593 H Λ ⊤ ν) (h' : g ∈ w938593 H Λ ⊤ (-ν)) : g = 1 :=
  sub_eq_zero.1 (w842307 ((w340474 γ).1 h).2 ((w340474 γ).1 h').2 fun v a b => by
    have p := a.2; have q := b.2; rw [dotProduct_neg] at q; omega)
theorem w811723 (γ : w161820 H R) {u} (h : g ∈ G H (w095070 Λ ν) ⊤) (h' : g' ∈ G H (w095070 Λ ν) ⊤) (e : g * g' = 1) (hu : u ∈ w938593 H Λ ⊤ ν) :
    g * u * g' ∈ w938593 H Λ ⊤ ν := by
  obtain ⟨p, q⟩ := (w340474 γ).1 hu
  refine (w340474 γ).2 ⟨((w165530 γ h).mul p).mul (w165530 γ h'), ?_⟩
  rw [show g * u * g' - 1 = g * (u - 1) * g' by rw [mul_sub, sub_mul, mul_one, e]]
  exact w680974 (S := v836415 Λ ν 0) (w680974 (w433694 h) q fun v a w b => ⟨add_mem a.1 b.1, by
    rw [add_dotProduct, (w844146.1 a).2, zero_add]; exact b.2⟩) (w433694 h') fun v a w b => ⟨add_mem a.1 b.1, by
    rw [add_dotProduct, (w844146.1 b).2, add_zero]; exact a.2⟩
theorem w206271 (σ : Std H) (h : 0 < H.wt i ⬝ᵥ 1) : 0 ≤ H.wt i := (σ.base.2 i).resolve_right fun f =>
  h.not_ge (Finset.sum_nonpos fun k _ => by simpa using f k)
variable (H Λ) in
def v441415 (ν : Fin l → ℤ) : Prop := ∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν
theorem v441415.v480196 (d : v441415 H Λ ν) (σ : Std H) (i) (_ : H.wt i ≠ 0) (h : H.wt i ∈ {v | v ∈ Λ ∧ 0 < v ⬝ᵥ (-1)}) : H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0 := by
  obtain ⟨j, e⟩ := w224517 σ i
  have := d j (w532924 e h.1) (w206271 σ (by rw [w964868 e, ← dotProduct_neg]; exact h.2))
  rw [w964868 e] at this
  exact ⟨h.1, by omega⟩
section
variable (γ' : w112899 H O.toSubring) (φ : w931262 O ϖ) {g : w427199 n K}
include γ' φ
theorem w112899.w470124 [IsLocalRing O.toSubring] (w641148 : w213321 H O.toSubring Λ) (d : v441415 H Λ ν) (d' : v441415 H Λ μ) (hg : g ∈ G H Λ O.toSubring)
    (h : w007812 H Λ O.toSubring (H.w857491 ν ϖ) (g * H.w857491 μ ϖ)) : μ = ν := by
  have γ := (γ'.map O.toSubring.subtype).tow161820
  have σ := γ'.w739279
  obtain ⟨u, a1, s, a2, v, a3, t, w560602, v', w531508, rfl⟩ := γ'.w001357 w641148 (w546576 σ).v480196 (w546576 σ).v480196 hg
  obtain ⟨u0, w747348, w583709⟩ := w340419 γ a1
  obtain ⟨s0, ⟨c1, w, c2, ω, w915672, w905775⟩, w383179⟩ := w247045.v308409 γ a2
  obtain ⟨ρ, hρ⟩ := v757872 w ν
  have h1 : w007812 H Λ O.toSubring (u * s * (v * t * v') * H.w857491 μ ϖ) (u * (s * (v * H.w857491 μ ϖ))) := by
    simpa only [mul_assoc] using (((w927146 φ.mem w531508 (d'.v480196 σ)).mul t).trans (w444931 w560602)).mul (u * s * v)
  have h2 := (((w927146 φ.mem w747348 (d.v480196 σ)).symm γ).trans ((h.trans h1).mul u0)).mul s0
  rw [← mul_assoc u0, mul_eq_one_comm.1 w583709, one_mul, ← mul_assoc s0, mul_eq_one_comm.1 w383179, one_mul, c2.w857491 hρ] at h2
  obtain ⟨k, w456038, w475049⟩ := ((h2.symm γ).trans ⟨s0, c1, rfl⟩).mul (H.w857491 (-ρ) ϖ)
  rw [mul_eq_one_comm.1 (w082909 ρ ϖ), one_mul] at w475049
  have := box σ (ν := μ - ρ) (B := 0) fun a => (φ.pow _).1 (by
    have := w740360 γ'.two w456038 a a
    rw [← w475049, w555103.w857491, w555103.w857491, diagonal_mul, mul_diagonal, w336119 γ (w087733 a3), one_mul, ← Units.val_mul, ← _root_.zpow_add] at this
    rwa [zero_add, sub_eq_neg_add, dotProduct_add])
  obtain rfl : μ = ρ := sub_eq_zero.1 (le_antisymm this.2 this.1)
  have p : ∀ {ν}, v441415 H Λ ν → ∀ v, v010796 H 1 Λ v → 0 ≤ v ⬝ᵥ ν := fun d => by rintro _ ⟨⟨i, rfl⟩, a, b⟩; exact d i a (w206271 σ b)
  exact σ.w424817 (w546576 σ) (p d) (p d') w915672 fun v => w905775 v ▸ hρ v
theorem w112899.w686410 (hg : g ∈ G H Λ ⊤) : ∃ ν, v441415 H Λ ν ∧ ∃ k ∈ G H Λ O.toSubring, w007812 H Λ O.toSubring (H.w857491 ν ϖ) (k * g) := by
  have γ := (γ'.map O.toSubring.subtype).tow161820
  have σ := γ'.w739279
  let D : w427199 n K → Prop := fun y => ∃ k ∈ G H Λ O.toSubring, w007812 H Λ O.toSubring y (k * g)
  have w407988 : ∀ {k y}, k ∈ G H Λ O.toSubring → D y → D (k * y) := fun a ⟨k, b, c⟩ => ⟨_, mul_mem a b, mul_assoc _ k g ▸ c.mul _⟩
  have w927134 : ∀ {y y'}, w007812 H Λ O.toSubring y y' → D y → D y' := fun a ⟨k, b, c⟩ => ⟨k, b, (a.symm γ).trans c⟩
  let S : Set (Fin l → ℤ) := {ν | ∃ μ, w682062 H Λ μ ∧ ∃ u ∈ w938593 H Λ (⊤ : Subring K) μ, D (u * H.w857491 ν ϖ)}
  have fin : S.Finite := by
    obtain ⟨B, hB⟩ := φ.bound g
    refine (Set.finite_Icc _ _).subset fun ν ⟨μ, _, u, p, k, q, k', q', e⟩ => box σ (B := B) fun a => (φ.pow _).1 ?_
    have := w138027 (w138027 (w740360 γ'.two q) hB) (w740360 γ'.two q') a a
    rwa [mul_smul_comm, smul_mul_assoc, ← e, Matrix.smul_apply, w555103.w857491, mul_diagonal, w336119 γ p, one_mul, smul_eq_mul, ← Units.val_mul,
      ← _root_.zpow_add] at this
  have w589363 : ∀ (ρ) {ε : Kˣ}, ε ∈ O.toSubring.toSubmonoid.units → H.w857491 ρ ε ∈ G H Λ O.toSubring := fun ρ ε p =>
    w202949 (w468405.2 ⟨_, fun k => zpow_mem p _, w495937 ρ ε⟩)
  have ne : S.Nonempty := by
    obtain ⟨u, p, t, q, k, r, e⟩ := γ'.w451289 (w546576 σ) hg
    obtain ⟨v, -, rfl⟩ := w468405.1 q
    choose ν ε a b using fun s => φ.fac (v s)
    refine ⟨ν, 1, w546576 σ, u, p, w927134 ⟨_, mul_mem (w202949 (w468405.2 ⟨ε, a, rfl⟩)) r, ?_⟩ ⟨1, one_mem _, .v712382 (one_mul g).symm⟩⟩
    rw [e, w495937, ← mul_assoc, mul_assoc u, mul_assoc u, w119666, ← mul_assoc, show v = (fun s => ϖ ^ ν s) * ε from funext b]
  obtain ⟨ν, ⟨μ, w575353, u, p, q⟩, w382937⟩ := Set.exists_max_image S (fun ν => ∑ a, (H.wt a ⬝ᵥ ν) ^ 2) fin ne
  have h0 : D (H.w857491 ν ϖ) := by
    refine w623741 σ w575353.v480196 (P := fun ρ => ∀ u ∈ w938593 H Λ (⊤ : Subring K) ρ, u ∈ w938593 H Λ ⊤ μ → D (u * H.w857491 ν ϖ) → D (H.w857491 ν ϖ))
      (fun i ρ ρ₀ ρ' r r' f d ih u p1 p2 q => ?_) (fun ρ h u p1 p2 q => ?_) w575353 u p p q
    swap
    · rwa [w653124 γ p2 (w466153 p1 fun i _ b => ⟨b.1, h i b.1 b.2⟩), one_mul] at q
    obtain ⟨j, e⟩ := w224517 σ i
    have hi := w261365 d.pos.ne'
    obtain ⟨v, w573381, a, rfl⟩ := split γ d.mem d.pos p1
    have v0 : v ∈ w938593 H Λ ⊤ ρ₀ := w466153 w573381 fun a _ c => ⟨c.1, (d.w000418 a (fun f => c.2.2 (by rw [f])) c.1 c.2.1).1⟩
    have up : ∀ {v : w427199 n K}, v ∈ w938593 H Λ ⊤ ρ₀ → v ∈ w938593 H Λ ⊤ ρ' := fun h => w466153 h fun a _ c =>
      let ⟨s, t⟩ := d.v156897 σ r c.1 c.2; ⟨c.1, (d.w000418 a s c.1 t).2⟩
    have w790841 : x H i (-a) ∈ w938593 H Λ ⊤ μ := w747137 d.mem (by rw [dotProduct_neg] at f; omega) trivial
    by_cases ha : a ∈ O.toSubring
    · have z : ∀ b : K, x H i b ∈ G H (w095070 Λ ρ₀) ⊤ := fun b => w808477 hi ⟨d.mem, d.zero⟩ trivial
      refine ih _ (up (w811723 γ (z _) (z _) (mul_eq_one_comm.1 (w528672 γ hi a)) v0)) (by rw [mul_assoc]; exact mul_mem w790841 p2) ?_
      simpa only [mul_assoc] using w407988 (w808477 hi d.mem (neg_mem ha)) q
    obtain ⟨a', e1⟩ : ∃ a', a = (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a' := ⟨_, (Units.mul_inv_cancel_left _ _).symm⟩
    rw [mul_assoc, e1, ← w382173, ← mul_assoc] at q
    by_cases ha' : a' ∈ O.toSubring
    · exact ih v (up v0) (by simpa only [mul_assoc, w528672 γ hi, mul_one] using mul_mem p2 w790841) (w927134 ⟨_, w808477 hi d.mem ha', rfl⟩ q)
    exfalso
    obtain ⟨a', rfl⟩ : IsUnit a' := isUnit_iff_ne_zero.2 fun z => ha' (z ▸ zero_mem _)
    obtain ⟨m, τ, b, c, k, w456038, w475049⟩ := γ'.v388146 hi d.mem e a' ha'
    obtain ⟨s, ε, w042049, rfl⟩ := φ.fac a'
    have s1 : ¬0 ≤ s := fun z => ha' (mul_mem ((φ.pow _).2 z) w042049.1)
    have s2 : ¬0 ≤ H.wt i ⬝ᵥ ν + s := fun z => ha (by
      rw [e1, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; exact mul_mem ((φ.pow _).2 z) w042049.1)
    have := w382937 (ν + s • τ) ⟨ρ', r', _, mul_mem (up v0) (w747137 (a := (ϖ ^ (H.wt j ⬝ᵥ ν)).1 * b) (w532924 e d.mem)
      (by have := d.neg; rw [w964868 e]; omega) trivial), w927134 ⟨_, mul_mem (w589363 τ w042049) w456038, by
        rw [w475049, ← w019502, ← w571527, w679642, mul_assoc v (x H j _), ← mul_assoc (x H j _) (H.w857491 ν ϖ), ← w382173]
        simp only [mul_assoc]⟩ q⟩
    have f1 := v489398 c ν
    have f2 := mul_pos (w008415 c) (mul_pos_of_neg_of_neg (not_le.1 s1) (not_le.1 s2))
    have w207706 : ∑ a, (H.wt a ⬝ᵥ (ν + s • τ)) ^ 2 = ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 + s * (2 * ∑ a, H.wt a ⬝ᵥ τ * H.wt a ⬝ᵥ ν) + s ^ 2 * ∑ a, (H.wt a ⬝ᵥ τ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    simp only [w207706, f1] at this
    nlinarith
  obtain ⟨ρ, h1, w382937⟩ := Set.exists_max_image {ν | D (H.w857491 ν ϖ)} (fun ν => ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ 1)
    (fin.subset fun ν h => ⟨1, w546576 σ, 1, one_mem _, by rwa [one_mul]⟩) ⟨ν, h0⟩
  refine ⟨ρ, fun i a b => by_contra fun f => ?_, h1⟩
  have hi : H.wt i ≠ 0 := w261365 (ν := ρ) (by omega)
  obtain ⟨j, e⟩ := w224517 σ i
  obtain ⟨m, τ, c, hm⟩ := γ'.w255345 i j hi e
  obtain ⟨s, s1, s2⟩ := γ'.w416230 c hm
  have w624511 := mul_mem (mul_mem (w808477 hi a (one_mem _)) (w808477 (w885192 e hi) (w532924 e a) s1)) (w808477 hi a (one_mem _))
  have := w382937 (ρ - (H.wt i ⬝ᵥ ρ) • τ) (w927134 ⟨_, w624511, s2.w857491 (fun v => by
    simp only [w981999, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, c.two, smul_eq_mul]; ring) ϖ⟩ (w407988 w624511 h1))
  have f1 := v489398 c 1
  have f2 := mul_pos (mul_pos (w008415 c) (w414510 b hi)) (neg_pos.2 (not_le.1 f))
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at this
  rw [← f1] at f2
  nlinarith
end

theorem w081948 (w641148 : w710439) : w800042 := fun n l H σ => by
  obtain ⟨c, hc⟩ := w948242 w641148 σ
  refine ⟨c + 1, by omega, fun Λ K _ O ϖ d ok g hg => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.v791575
  have γ := (γ'.map O.toSubring.subtype).tow161820
  obtain ⟨ν, p, k, q, r⟩ := γ'.w686410 (w145921 d) hg
  obtain ⟨k', q', e⟩ := w086024 γ q
  refine ⟨ν, ⟨p, k', q', ?_⟩, fun μ ⟨p', w456038, w087246, r1⟩ => γ'.w470124 (w145921 d) (b Λ) p p' (mul_mem q w087246) (r.trans (mul_assoc k w456038 _ ▸ w007812.mul r1 k))⟩
  have := (r.symm γ).mul k'
  rwa [← mul_assoc, mul_eq_one_comm.1 e, one_mul] at this

end w581521.w476069.v011509
