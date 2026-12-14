module
public import P.M20197

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [w523590 k K] {σ : v088177} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.w380327 → k[X][Y]}

private theorem w775598 {A : w385141 k K} {s f : K} {P : v921748 k K} (h : w279540 A s P) (hf : f ≠ 0) :
    w279540 (A - w269440 k f) (s * f) P := by
  rw [w279540, map_mul, h, P.w719894 hf, ← WithZero.exp_add, Finsupp.sub_apply, w042603, sub_eq_add_neg]

theorem w788771.v229617 {A : w385141 k K} {s : Fin 3 → K} {E : k[X][Y]} (h : w788771 A s E) {f : K} (hf : f ≠ 0) :
    w788771 (A - w269440 k f) (fun j => s j * f) E ∧ w125730 (fun j => s j * f) = w125730 s ∧
      w949413 (fun j => s j * f) = w949413 s := by
  have hx : w125730 (fun j => s j * f) = w125730 s := mul_div_mul_right _ _ hf
  have hy : w949413 (fun j => s j * f) = w949413 s := mul_div_mul_right _ _ hf
  refine ⟨⟨⟨fun i => ?_, fun P => (h.free P).imp (w775598 · hf) (w775598 · hf), ?_, ?_⟩,
    ?_, h.w639936, ?_⟩, hx, hy⟩
  · rcases eq_or_ne (s i) 0 with e | e
    · simp [e]
    rw [w756711 (mul_ne_zero e hf), w837436 e hf]
    convert (w756711 e).1 (h.mem i) using 1
    abel
  · rw [hx]; exact h.transcendental
  · rw [hx, hy]; exact h.w477668
  · rw [hx, hy]; exact h.w284285
  · rw [hx]; exact h.w346957

namespace v088177

theorem w821392 (hg : w236986 k K = σ.g) {x₀ : K} (hx₀ : w903725 k x₀) {s : σ.Γ → Fin 3 → K}
    (hs : ∀ c, w788771 (((4 : ℕ) : ℤ) • w963748 k x₀) (s c) (G c)) (hξ : ξ = w125730 (s σ.w827718))
    (w202142 : υ = w949413 (s σ.w827718)) {a : k} (ha : a ≠ 0)
    (hN : ∀ c j, σ.w462496 ξ υ G N c j = a • (s c j * w093574 k ξ x₀ ^ 4))
    (hmem : ∀ t, σ.w000012 ξ υ G N t ∈ w943667 k ξ (σ.wt t))
    (hcov : ∀ P : v921748 k K, w966096 (w125730 (s (σ.base 0))) (w949413 (s (σ.base 0))) (G (σ.base 0)) P ∨
      w966096 (w125730 (s (σ.base 1))) (w949413 (s (σ.base 1))) (G (σ.base 1)) P)
    (w585416 : ∀ P : v921748 k K, P.v121985 (s σ.w827718 0) + (((4 : ℕ) : ℤ) • w963748 k x₀) P ≤ 1) :
    σ.v420879 ξ υ G N ∧ (∀ c, σ.w940468 ξ υ G N c = w125730 (s c)) ∧ ∀ c, σ.w225255 ξ υ G N c = w949413 (s c) := by
  have hsep : w903725 k ξ := hξ ▸ (hs σ.w827718).w346957
  have hD : w093574 k ξ x₀ ≠ 0 := (w646193 hsep).1 hx₀
  have ha' : algebraMap k K a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have hf : algebraMap k K a * w093574 k ξ x₀ ^ 4 ≠ 0 := mul_ne_zero ha' (pow_ne_zero _ hD)
  have w114966 : ∀ c, σ.w462496 ξ υ G N c = fun j => s c j * (algebraMap k K a * w093574 k ξ x₀ ^ 4) :=
    fun c => funext fun j => by rw [hN, Algebra.smul_def]; ring
  have w672845 : ((4 : ℕ) : ℤ) • w963748 k x₀ - w269440 k (algebraMap k K a * w093574 k ξ x₀ ^ 4) =
      ((4 : ℕ) : ℤ) • w963748 k ξ := by
    rw [w837436 ha' (pow_ne_zero _ hD), w823434.2 ⟨a, rfl⟩, zero_add, ← zpow_natCast, w282975,
      w101210 hsep hx₀, smul_add, add_sub_cancel_right]
  have hc : ∀ c, w788771 (((4 : ℕ) : ℤ) • w963748 k ξ) (σ.w462496 ξ υ G N c) (G c) ∧
      w125730 (σ.w462496 ξ υ G N c) = w125730 (s c) ∧ w949413 (σ.w462496 ξ υ G N c) = w949413 (s c) := by
    intro c
    rw [w114966 c, ← w672845]
    exact (hs c).v229617 hf
  have hcx : ∀ c, σ.w940468 ξ υ G N c = w125730 (s c) := fun c => (hc c).2.1
  have w924030 : ∀ c, σ.w225255 ξ υ G N c = w949413 (s c) := fun c => (hc c).2.2
  have w795580 : ∀ c, (G c).natDegree = σ.w095456 := fun c => by
    have e := (hc c).1.v416253
    rw [map_zsmul, (w408814 hsep).1, hg, smul_eq_mul] at e
    simp only [w095456]
    push_cast at e
    omega
  have w916552 : ∀ P : v921748 k K, -1 ≤ P.v121985 ξ := fun P => by
    have e := congrArg (· P) (hs σ.w827718).w720516
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, Finsupp.add_apply,
      w042603, ← hξ] at e
    have := w585416 P
    omega
  refine ⟨⟨hg, w795580, fun c => (hc c).1, (hcx _).trans hξ.symm, (w924030 _).trans w202142.symm, hmem, fun P => ?_, w916552⟩,
    hcx, w924030⟩
  simpa only [w044132, hcx, w924030] using hcov P

omit [IsAlgClosed k] [w523590 k K] in
theorem v420879.w566977 (h : σ.v420879 ξ υ G N) : w309741 ξ υ (G σ.w827718) :=
  h.w915059.w761204.1

omit [IsAlgClosed k] [w523590 k K] in
theorem v420879.w605801 (h : σ.v420879 ξ υ G N) : w903725 k ξ :=
  h.w915059.w761204.2.1

theorem v420879.w720516 (h : σ.v420879 ξ υ G N) (c : σ.Γ) :
    (w269440 k (σ.w940468 ξ υ G N c))⁻ = w269440 k (σ.w462496 ξ υ G N c 0) + ((4 : ℕ) : ℤ) • w963748 k ξ :=
  (h.w667821 c).tow449565.w720516

theorem v420879.w568911 (h : σ.v420879 ξ υ G N) (c : σ.Γ) (P : v921748 k K) :
    σ.w044132 ξ υ G N c P ↔ w279540 (((4 * σ.w095456 : ℕ) : ℤ) • w963748 k ξ)
      (σ.w777204 ξ υ G (4 * σ.w095456) (N (σ.s c 0) * σ.w673880 G N c)) P := by
  have e : ((4 * σ.w095456 : ℕ) : ℤ) • w963748 k ξ = ((G c).natDegree : ℤ) • (((4 : ℕ) : ℤ) • w963748 k ξ) := by
    rw [h.natDegree_eq c, smul_smul]
    congr 1
    push_cast
    ring
  rw [h.w915059.w237724 c, e, (h.w667821 c).w476935]

theorem Core.w245800 {x : σ.w420227 → k} (h : Core x) (hA : σ.v420879 ξ υ (w399135 x) (w872776 x)) :
    w847755 x ξ υ :=
  { hA with value := h.w643050 hA.w915059 }

omit [IsAlgClosed k] [w523590 k K] in
theorem w847755.w881421 {x : σ.w420227 → k} (h : w847755 x ξ υ) (c : σ.Γ) (t : σ.w380327) :
    σ.w000012 ξ υ (w399135 x) (w872776 x) t *
        aevalAeval (σ.w940468 ξ υ (w399135 x) (w872776 x) c) (σ.w225255 ξ υ (w399135 x) (w872776 x) c)
          (derivative (w399135 x c)) ^ (σ.wt t * σ.w095456) =
      aevalAeval (σ.w940468 ξ υ (w399135 x) (w872776 x) c) (σ.w225255 ξ υ (w399135 x) (w872776 x) c)
        (w136368 x c t) * w093574 k ξ (σ.w940468 ξ υ (w399135 x) (w872776 x) c) ^ σ.wt t := by
  have hG : aevalAeval (σ.w940468 ξ υ (w399135 x) (w872776 x) c) (σ.w225255 ξ υ (w399135 x) (w872776 x) c)
      (derivative (w399135 x c)) ≠ 0 :=
    (h.w667821 c).w284285.w417036.2 (h.w667821 c).w346957
  rw [h.value c t, w598524, w916766, div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero _ hG)]

end v088177

end w439130.w250134
