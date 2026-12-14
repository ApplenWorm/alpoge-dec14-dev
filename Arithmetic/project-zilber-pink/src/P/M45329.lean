import P.M23170
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
variable {i j i' j' : Fin n} {m m' : ℤ} {ν ν' ρ v : Fin l → ℤ} {Λ : v574918 l}

abbrev w707904 (l : ℕ) := Module.End ℤ (Fin l → ℤ)
def w785338 (v ν : Fin l → ℤ) : w707904 l where
  toFun w := w - (w ⬝ᵥ ν) • v
  map_add' a b := by rw [add_dotProduct, add_smul]; abel
  map_smul' c a := by rw [smul_dotProduct, RingHom.id_apply, smul_sub, smul_assoc]
theorem w224420 (v ν w : Fin l → ℤ) : w785338 v ν w = w - (w ⬝ᵥ ν) • v := rfl
theorem w851902 (v ν w μ : Fin l → ℤ) : w785338 v ν w ⬝ᵥ μ = w ⬝ᵥ μ - w ⬝ᵥ ν * v ⬝ᵥ μ := by rw [w224420, sub_dotProduct, smul_dotProduct, smul_eq_mul]
theorem w129986.v153280 (c : w129986 H i j m ν) (w) : w785338 (H.wt i) ν (w785338 (H.wt i) ν w) = w := by
  rw [w224420 _ _ (w785338 _ _ _), w851902, c.two, w224420]; module
theorem w129986.w007619 (c : w129986 H i j m ν) : w785338 (H.wt i) ν * w785338 (H.wt i) ν = 1 := LinearMap.ext c.v153280
theorem w129986.w344810 (c : w129986 H i j m ν) : w785338 (H.wt i) ν (H.wt i) = -H.wt i := by rw [w224420, c.two]; module
theorem w129986.symm (c : w129986 H i j m ν) : w129986 H j i m (-ν) :=
  ⟨(add_comm _ _).trans c.w224517, c.ne, by rw [dotProduct_neg, c.w367541, neg_neg], by
    rw [← neg_sub, smul_neg, c.w059037, ← smul_neg, diagonal_neg]; simp only [dotProduct_neg],
    fun a => by have := c.w236842 a; rw [dotProduct_neg]; omega, fun k => by
      simp only [dotProduct_neg, neg_mul, Finset.sum_neg_distrib, mul_neg, c.form, neg_sq, c.v480196, Pi.neg_apply]⟩
theorem w129986.w398963 (c : w129986 H i j m ν) : w785338 (H.wt j) (-ν) = w785338 (H.wt i) ν := LinearMap.ext fun w => by
  rw [w224420, w224420, c.v480196, dotProduct_neg, neg_smul_neg]
theorem w310144 {M : w427199 n R} (h : M ∈ w681938 H R {v}) {b} (e : M *ᵥ Pi.single b 1 ≠ 0) : H.wt b + v ∈ Set.range H.wt := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 e
  exact ⟨a, by_contra fun f => ha (by simpa using h a b fun g => f (sub_eq_iff_eq_add'.1 g))⟩
variable (H Λ ρ) in
def v010796 (v : Fin l → ℤ) : Prop := v ∈ Set.range H.wt ∧ v ∈ Λ ∧ 0 < v ⬝ᵥ ρ
variable (H Λ ρ) in
def w682664 (v : Fin l → ℤ) : Prop := v010796 H ρ Λ v ∧ ∀ a b, v010796 H ρ Λ a → v010796 H ρ Λ b → v ≠ a + b
variable (H) in
def w358701 (p : (Fin l → ℤ) → Prop) : Set (w707904 l) := {ω | ∃ i j m ν, w129986 H i j m ν ∧ p (H.wt i) ∧ ω = w785338 (H.wt i) ν}
variable (H Λ) in
def w104045 : Submonoid (w707904 l) := .closure (w358701 H (· ∈ Λ))
theorem w452039 (c : w129986 H i j m ν) (h : H.wt i ∈ Λ) : w785338 (H.wt i) ν ∈ w104045 H Λ := Submonoid.subset_closure ⟨i, j, m, ν, c, h, rfl⟩
theorem w685937 : w104045 H Λ ≤ w813652 (w104045 H Λ) := Submonoid.closure_le.2 (by rintro _ ⟨i, j, m, ν, c, h, rfl⟩; exact ⟨_, w452039 c h, c.w007619, c.w007619⟩)
theorem v010796.v560486 (h : v010796 H ρ Λ v) (h' : v010796 H ρ Λ (-v)) : False := by
  have := h.2.2; have := h'.2.2; rw [neg_dotProduct] at this; omega
theorem v010796.v164908 (h : v010796 H ρ Λ v) : v ≠ 0 := fun e => by simpa [e] using h.2.2
theorem w399727 {p : (Fin l → ℤ) → Prop} (h : ∀ v, v010796 H ρ Λ v → (∀ w, v010796 H ρ Λ w → w ⬝ᵥ ρ < v ⬝ᵥ ρ → p w) → p v)
    (w573381 : v010796 H ρ Λ v) : p v := by
  induction e : (v ⬝ᵥ ρ).toNat using Nat.strong_induction_on generalizing v with
  | _ k ih => exact h v w573381 fun w a b => ih _ (by have := a.2.2; omega) a rfl
theorem v439092 (h : ∀ a, w682664 H ρ Λ a → a ⬝ᵥ ν ≤ 0) (w573381 : v010796 H ρ Λ v) : v ⬝ᵥ ν ≤ 0 :=
  w399727 (p := fun v => v ⬝ᵥ ν ≤ 0) (fun v a ih => by_contra fun e => e (h v ⟨a, by
    rintro b c d f rfl
    have := d.2.2; have := f.2.2; have := ih b d; have := ih c f
    rw [add_dotProduct] at *
    omega⟩)) w573381

variable (σ : Std H) {ω : w707904 l}
include σ
theorem Std.v383748 (c : w129986 H i j m ν) (w573381 : v ∈ Set.range H.wt) (h : 0 < v ⬝ᵥ ν) :
    v - H.wt i ∈ Set.range H.wt ∧ w785338 (H.wt i) ν v ∈ Set.range H.wt := by
  obtain ⟨b, rfl⟩ := w573381
  have m0 : (m / 2 : ℝ) ≠ 0 := by simpa using c.ne
  have s := w051010 (H := H) (R := ℝ) (ν := ν) b
  have w747348 := c.w162415 σ.w794610 (μ := m / 2) (by ring) s
  have w583709 := c.w162415 σ.w794610 (μ := m / 2) (by ring) (w053976 s c.w367541)
  rw [c.z (w053976 s c.two) (by omega), mulVec_zero, zero_add] at w747348
  have e := w911262 (H := H) (R := ℝ) (S := {H.wt j}) rfl
  have n1 : ad H.L ℝ (Pi.single j 1) *ᵥ Pi.single b 1 ≠ 0 := fun f => by
    rw [f, mulVec_zero] at w747348
    simpa [m0, h.ne'] using congrFun w747348 b
  have w570428 := w310144 e n1
  rw [c.v480196, ← sub_eq_add_neg] at w570428
  refine ⟨w570428, ?_⟩
  obtain f | f : H.wt b ⬝ᵥ ν = 1 ∨ H.wt b ⬝ᵥ ν = 2 := by have := c.w236842 b; omega
  · rwa [w224420, f, one_smul]
  · rw [w224420, f, two_smul, sub_eq_add_neg, neg_add, ← c.v480196]
    refine w310144 (w680974 e e (by rintro _ rfl _ rfl; rfl)) fun g => ?_
    rw [w747348, mulVec_mulVec _ (ad H.L ℝ (Pi.single j 1)) (ad H.L ℝ (Pi.single j 1)), g, f, mulVec_smul, mulVec_zero, ← add_smul,
      eq_comm, smul_eq_zero] at w583709
    exact w583709.elim (fun t => m0 (by push_cast at t; linarith)) n1
theorem Std.w848984 (c : w129986 H i j m ν) (w573381 : v ∈ Set.range H.wt) : w785338 (H.wt i) ν v ∈ Set.range H.wt := by
  rcases lt_trichotomy 0 (v ⬝ᵥ ν) with h | h | h
  exacts [(σ.v383748 c w573381 h).2, by rwa [w224420, ← h, zero_smul, sub_zero], c.w398963 ▸ (σ.v383748 c.symm w573381 (by simpa using h)).2]
theorem Std.w708573 (w573381 : v ∈ Set.range H.wt) : -v ∈ Set.range H.wt := by
  obtain ⟨b, rfl⟩ := w573381; exact (σ.w224517 b).imp fun _ h => eq_neg_of_add_eq_zero_right h.1
theorem Std.w026641 (h : ω ∈ w104045 H Λ) : (∀ v ∈ Set.range H.wt, ω v ∈ Set.range H.wt) ∧ ∀ v, ω v - v ∈ Λ := by
  induction h using Submonoid.closure_induction with
  | one => exact ⟨fun _ a => a, fun v => by simp⟩
  | mul a b _ _ ha hb => exact ⟨fun v c => ha.1 _ (hb.1 v c), fun v => by simpa using add_mem (ha.2 (b v)) (hb.2 v)⟩
  | mem a h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    exact ⟨fun _ => σ.w848984 c, fun v => by rw [w224420, sub_sub_cancel_left]; exact neg_mem (zsmul_mem h _)⟩
theorem Std.w767972 (h : ω ∈ w104045 H Λ) (w573381 : v ∈ Λ) : ω v ∈ Λ := by simpa using add_mem ((σ.w026641 h).2 v) w573381
theorem Std.w625665 (h : ∀ v ∈ Set.range H.wt, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) (v) : ω v ⬝ᵥ ν' = v ⬝ᵥ ν := by
  rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_dotProduct, h _ (σ.base.1 k)]
theorem Std.conj' {ω' : w707904 l} (h : ∀ v ∈ Set.range H.wt, ω v ∈ Set.range H.wt) (h' : ∀ v ∈ Set.range H.wt, ω' v ∈ Set.range H.wt)
    (k : ω' * ω = 1) (c : w129986 H i j m ν) (c' : w129986 H i' j' m' ν') (e : H.wt i' = ω (H.wt i)) :
    ω * w785338 (H.wt i) ν = w785338 (H.wt i') ν' * ω := by
  have s : ∀ d, ∀ v ∈ Set.range H.wt, ω v ⬝ᵥ ν' - v ⬝ᵥ ν = d → v - d • H.wt i ∈ Set.range H.wt ∧
      ω (v - d • H.wt i) ⬝ᵥ ν' - (v - d • H.wt i) ⬝ᵥ ν = d := fun d v a b => ⟨by
    have := h' _ (σ.w848984 c' (h _ (σ.w848984 c a)))
    rwa [show w785338 (H.wt i') ν' (ω (w785338 (H.wt i) ν v)) = ω (v - d • H.wt i) by
      simp only [w224420, map_sub, map_smul, ← e, sub_dotProduct, smul_dotProduct, c'.two, ← b, smul_eq_mul]
      module, ← Module.End.mul_apply, k] at this, by simp only [map_sub, map_smul, ← e, sub_dotProduct, smul_dotProduct, c.two, c'.two, smul_eq_mul]; omega⟩
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, w224420, w224420, map_sub, map_smul, ← e, σ.w625665 (ω := ω) (ν := ν) (ν' := ν') ?_ v]
  rintro _ ⟨b, rfl⟩
  obtain ⟨a1, a2⟩ := s _ _ ⟨b, rfl⟩ rfl
  obtain ⟨a3, w560602⟩ := s _ _ a1 a2
  obtain ⟨⟨a, w531508⟩, -⟩ := s _ _ a3 w560602
  have := c.w236842 b
  have := c.w236842 a
  simp only [w531508, sub_dotProduct, smul_dotProduct, c.two, smul_eq_mul] at this
  omega
theorem Std.conj (h : ω ∈ w104045 H Λ) (c : w129986 H i j m ν) (c' : w129986 H i' j' m' ν') (e : H.wt i' = ω (H.wt i)) :
    ω * w785338 (H.wt i) ν = w785338 (H.wt i') ν' * ω :=
  let ⟨_, a, _, b⟩ := w685937 h; σ.conj' (σ.w026641 h).1 (σ.w026641 a).1 b c c' e
theorem Std.v467982 (w573381 : v010796 H ρ Λ v) : ∃ i j m ν, w129986 H i j m ν ∧ w682664 H ρ Λ (H.wt i) ∧ 0 < v ⬝ᵥ ν := by
  obtain ⟨b, rfl⟩ := w573381.1
  obtain ⟨_, _, μ, d⟩ := σ.w672810 w573381.v164908
  by_contra! e
  refine absurd (d.two ▸ v439092 (ν := μ) ?_ w573381) (by norm_num)
  rintro a h
  obtain ⟨i, rfl⟩ := h.1.1
  obtain ⟨j, m, ν, c⟩ := σ.w672810 h.1.v164908
  have a1 := c.w628307 μ
  rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, d.w628307] at a1
  exact nonpos_of_mul_nonpos_right (a1 ▸ mul_nonpos_of_nonneg_of_nonpos d.v585129.le (e i j m ν c h)) c.v585129

variable (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i ⬝ᵥ ρ ≠ 0)
include r
theorem Std.w881442 (w573381 : v ∈ Set.range H.wt) (h : v ∈ Λ) (h0 : v ≠ 0) : v010796 H ρ Λ v ∨ v010796 H ρ Λ (-v) := by
  obtain ⟨b, rfl⟩ := w573381
  exact (r b h0 h).lt_or_gt.symm.imp (fun a => ⟨⟨b, rfl⟩, h, a⟩) fun a => ⟨σ.w708573 ⟨b, rfl⟩, neg_mem h, by simpa using a⟩
theorem Std.w790262 (h : ω ∈ w104045 H Λ) (w573381 : v010796 H ρ Λ v) : v010796 H ρ Λ (ω v) ∨ v010796 H ρ Λ (-ω v) :=
  σ.w881442 r ((σ.w026641 h).1 v w573381.1) (σ.w767972 h w573381.2.1) fun e => let ⟨ω', _, _, b⟩ := w685937 h
    w573381.v164908 ((LinearMap.congr_fun b v).symm.trans (by rw [Module.End.mul_apply, e, map_zero]))
theorem Std.w097104 (c : w129986 H i j m ν) (s : w682664 H ρ Λ (H.wt i)) (w573381 : v010796 H ρ Λ v) (e : v ≠ H.wt i) : v010796 H ρ Λ (w785338 (H.wt i) ν v) := by
  refine (σ.w790262 r (w452039 c s.1.2.1) w573381).resolve_right fun h => ?_
  have d : 0 < v ⬝ᵥ ν := by
    have := h.2.2
    rw [neg_dotProduct, w851902] at this
    exact pos_of_mul_pos_left (b := H.wt i ⬝ᵥ ρ) (by have := w573381.2.2; omega) s.1.2.2.le
  have k := (σ.w881442 r (σ.v383748 c w573381.1 d).1 (sub_mem w573381.2.1 s.1.2.1) (sub_ne_zero.2 e)).resolve_right fun k => s.2 _ _ w573381 k (by abel)
  obtain ⟨b, rfl⟩ := w573381.1
  obtain f | f : H.wt b ⬝ᵥ ν = 1 ∨ H.wt b ⬝ᵥ ν = 2 := by have := c.w236842 b; omega
  · exact k.v560486 (by rwa [w224420, f, one_smul] at h)
  · exact s.2 _ _ k h (by rw [w224420, f]; module)
theorem Std.w697764 {p : (Fin l → ℤ) → Prop} (hs : ∀ v, w682664 H ρ Λ v → p v) (hr : ∀ i j m ν, w129986 H i j m ν → w682664 H ρ Λ (H.wt i) →
    ∀ v, v010796 H ρ Λ v → p v → p (w785338 (H.wt i) ν v)) (w573381 : v010796 H ρ Λ v) : p v := w399727 (fun v a ih => by
  obtain ⟨i, j, m, ν, c, s, d⟩ := σ.v467982 a
  by_cases e : v = H.wt i
  · exact hs v (e ▸ s)
  · have := σ.w097104 r c s a e
    exact c.v153280 v ▸ hr i j m ν c s _ this (ih _ this (by rw [w851902]; exact sub_lt_self _ (mul_pos d s.1.2.2)))) w573381
theorem Std.w935023 : w104045 H Λ = .closure (w358701 H (w682664 H ρ Λ)) := by
  refine le_antisymm (Submonoid.closure_le.2 ?_) (Submonoid.closure_mono fun _ ⟨i, j, m, ν, c, s, e⟩ => ⟨i, j, m, ν, c, s.1.2.1, e⟩)
  have k := fun v => σ.w697764 r (v := v) (p := fun v => ∀ i j m ν, w129986 H i j m ν → H.wt i = v → w785338 (H.wt i) ν ∈
      Submonoid.closure (w358701 H (w682664 H ρ Λ))) (fun v s i j m ν c e => Submonoid.subset_closure ⟨i, j, m, ν, c, e ▸ s, rfl⟩) (by
    intro i j m ν c s v a ih i' j' m' ν' c' e
    obtain ⟨b, rfl⟩ := a.1
    obtain ⟨_, _, _, d⟩ := σ.w672810 a.v164908
    have t : _ ∈ Submonoid.closure (w358701 H (w682664 H ρ Λ)) := Submonoid.subset_closure ⟨i, j, m, ν, c, s, rfl⟩
    have := mul_mem (mul_mem t (ih _ _ _ _ d rfl)) t
    rwa [σ.conj (w452039 c s.1.2.1) d c' e, mul_assoc, c.w007619, mul_one] at this)
  rintro _ ⟨i, j, m, ν, c, h, rfl⟩
  exact (σ.w881442 r ⟨i, rfl⟩ h c.v579514).elim (fun a => k _ a _ _ _ _ c rfl) fun a => c.w398963 ▸ k _ a _ _ _ _ c.symm c.v480196
theorem Std.w566256 {L : List (w707904 l)} (h : ∀ s ∈ L, s ∈ w358701 H (w682664 H ρ Λ)) : L.prod ∈ w104045 H Λ :=
  σ.w935023 r ▸ list_prod_mem fun s a => Submonoid.subset_closure (h s a)
theorem Std.w800454 (c : w129986 H i j m ν) (s : w682664 H ρ Λ (H.wt i)) (L : List (w707904 l)) (h : ∀ s ∈ L, s ∈ w358701 H (w682664 H ρ Λ))
    (e : v010796 H ρ Λ (-L.prod (H.wt i))) :
    ∃ L' : List (w707904 l), (∀ s ∈ L', s ∈ w358701 H (w682664 H ρ Λ)) ∧ L'.length < L.length ∧ L'.prod = L.prod * w785338 (H.wt i) ν := by
  induction L with
  | nil => exact (s.1.v560486 e).elim
  | cons t L ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    rcases σ.w790262 r (σ.w566256 r h2) s.1 with a | a
    · obtain ⟨i', j', m', ν', c', s', rfl⟩ := h1
      exact ⟨L, h2, by simp, by rw [List.prod_cons, mul_assoc, σ.conj (σ.w566256 r h2) c c'
        (by_contra fun f => (σ.w097104 r c' s' a (Ne.symm f)).v560486 e), ← mul_assoc, c'.w007619, one_mul]⟩
    · obtain ⟨L', a1, a2, a3⟩ := ih h2 a
      exact ⟨t :: L', List.forall_mem_cons.2 ⟨h1, a1⟩, by simpa, by simp [a3, mul_assoc]⟩
theorem Std.w996315 {p : w707904 l → Prop} (h1 : p 1) (hs : ∀ ω ∈ w104045 H Λ, ∀ i j m ν, w129986 H i j m ν → w682664 H ρ Λ (H.wt i) →
    v010796 H ρ Λ (ω (H.wt i)) → p ω → p (ω * w785338 (H.wt i) ν)) (h : ω ∈ w104045 H Λ) : p ω := by
  obtain ⟨L, a, rfl⟩ := Submonoid.exists_list_of_mem_closure ((σ.w935023 r).le h)
  clear h
  induction e : L.length using Nat.strong_induction_on generalizing L with
  | _ k ih =>
    obtain rfl | ⟨L, t, rfl⟩ := L.eq_nil_or_concat'
    · exact h1
    obtain ⟨i, j, m, ν, c, s, rfl⟩ := a t (by simp)
    have b := fun s h => a s (List.mem_append_left _ h)
    rw [List.prod_append, List.prod_singleton]
    rw [List.length_append, List.length_singleton] at e
    rcases σ.w790262 r (σ.w566256 r b) s.1 with d | d
    · exact hs _ (σ.w566256 r b) i j m ν c s d (ih _ (by omega) L b rfl)
    · obtain ⟨L', a1, a2, a3⟩ := σ.w800454 r c s L b d
      exact a3 ▸ ih _ (by omega) L' a1 rfl
theorem Std.w441427 (d : ∀ v, v010796 H ρ Λ v → 0 ≤ v ⬝ᵥ ν) (h : ω ∈ w104045 H Λ) :
    (∀ v, v010796 H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν) → ω ∈ w104045 H (w095070 Λ ν) :=
  σ.w996315 r (p := fun ω => (∀ v, v010796 H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν) → ω ∈ w104045 H (w095070 Λ ν))
    (fun _ => one_mem _) (fun ω a i j m μ c s b ih k => by
      obtain ⟨i', e⟩ := b.1
      obtain ⟨_, _, _, c'⟩ := σ.w672810 (i := i') (e ▸ b.v164908)
      have z : H.wt i' ⬝ᵥ ν = 0 := by
        have := d _ b; have := k _ s.1
        rw [Module.End.mul_apply, c.w344810, map_neg, neg_dotProduct] at this
        rw [e]; omega
      rw [σ.conj a c c' e] at k ⊢
      exact mul_mem (w452039 c' ⟨e ▸ b.2.1, z⟩) (ih fun v f => by simpa [w851902, z] using k v f)) h
theorem Std.w424817 (d : ∀ v, v010796 H ρ Λ v → 0 ≤ v ⬝ᵥ ν) (d' : ∀ v, v010796 H ρ Λ v → 0 ≤ v ⬝ᵥ ν') (h : ω ∈ w104045 H Λ) :
    (∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) → ν' = ν :=
  σ.w996315 r (p := fun ω => (∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) → ν' = ν) (fun k => funext fun s => by simpa using k (Pi.single s 1))
    (fun ω a i j m μ c s b ih k => ih fun v => by
      have h1 := d' _ b; have h2 := d _ s.1; have h3 := k (H.wt i); have h4 := k (w785338 (H.wt i) μ v)
      rw [Module.End.mul_apply, c.w344810, map_neg, neg_dotProduct] at h3
      rw [Module.End.mul_apply, c.v153280, w851902, show H.wt i ⬝ᵥ ν = 0 by omega] at h4
      omega) h
theorem Std.w464368 (h : ω ∈ w104045 H Λ) : (∀ v, v010796 H ρ Λ v → v010796 H ρ Λ (ω v)) → ω = 1 :=
  σ.w996315 r (p := fun ω => (∀ v, v010796 H ρ Λ v → v010796 H ρ Λ (ω v)) → ω = 1) (fun _ => rfl)
    (fun ω _ i j m μ c s b _ k => (b.v560486 (by simpa [c.w344810] using k _ s.1)).elim) h

end w581521.w476069
