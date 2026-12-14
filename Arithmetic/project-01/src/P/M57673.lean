import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M72952
import P.M77920
import P.M89167
import P.M57335

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K

namespace v844034

def v201174 (b c j : ℕ) : ℕ := c / b ^ j % b

def w845128 (g r c j i : ℕ) : ℕ := v201174 r (v201174 (r ^ g * r ^ g) c j / r ^ g) i

def w841755 (g r c j i : ℕ) : ℕ := v201174 r (v201174 (r ^ g * r ^ g) c j % r ^ g) i

def w511031 (g t d j i : ℕ) : ℤ := (v201174 (2 * t + 1) (v201174 ((2 * t + 1) ^ g) d j) i : ℤ) - t

def w733344 (g r l c t d : ℕ) : List (List ℤ) := (List.range g).map fun i => (List.range g).map fun i' =>
  ((List.range l).map fun j => (r * w511031 g t d j i + w845128 g r c j i) * (r * w511031 g t d j i' + w845128 g r c j i')).sum

def w379932 (g r l c t d : ℕ) : ℤ := ((List.range l).map fun j => ((List.range g).map fun i =>
  (w845128 g r c j i + 2 * r * w511031 g t d j i) * w841755 g r c j i).sum).sum

def v116123 (ζ : w340002) (z : ℤ) : w340002 := ζ ^ z.toNat * ζ⁻¹ ^ (-z).toNat

def v159054 (g : ℕ) (L : List (List ℤ)) : ℕ := ((List.range g).map fun i => (L.getD i []).getD i 0).sum.toNat

def w398963 (ζ : w340002) (g r l c t : ℕ) (L : List (List ℤ)) : w340002 :=
  ((List.range (((2 * t + 1) ^ g) ^ l)).map fun d =>
    if w733344 g r l c t d = L then v116123 ζ (w379932 g r l c t d) else 0).sum

def v599993 (ζ : w340002) (g r l N : ℕ) (L : List (List ℤ)) : List (List ℕ × w340002) :=
  if v159054 g L ≤ N then (List.range ((r ^ g * r ^ g) ^ l)).map fun c =>
    ((List.range l).map (v201174 (r ^ g * r ^ g) c), w398963 ζ g r l c (v159054 g L) L) else []

def w141433 (ζ : w340002) (g r l N : ℕ) : List (List (List ℕ × w340002)) :=
  (List.range ((r ^ g * r ^ g) ^ l)).flatMap fun c => (List.range (((2 * N + 1) ^ g) ^ l)).map fun d =>
    v599993 ζ g r l N (w733344 g r l c N d)

section
attribute [local irreducible] Computable
variable {α : Type} [Primcodable α] {g r l c t d j i : α → ℕ} {L : α → List (List ℤ)}

@[fun_prop] theorem w162480 (a : Computable r) (b : Computable c) (e : Computable j) :
    Computable fun x => v201174 (r x) (c x) (j x) := w686899.v144078 (w686899.v964276 b (w686899.pow a e)) a

@[fun_prop] theorem w564728 (a : Computable g) (b : Computable r) (e : Computable c) (f : Computable j)
    (h : Computable i) : Computable fun x => w845128 (g x) (r x) (c x) (j x) (i x) :=
  w162480 b (w686899.v964276 (w162480 (w686899.mul (w686899.pow b a) (w686899.pow b a)) e f) (w686899.pow b a)) h

@[fun_prop] theorem w054413 (a : Computable g) (b : Computable r) (e : Computable c) (f : Computable j)
    (h : Computable i) : Computable fun x => w841755 (g x) (r x) (c x) (j x) (i x) :=
  w162480 b (w686899.v144078 (w162480 (w686899.mul (w686899.pow b a) (w686899.pow b a)) e f) (w686899.pow b a)) h

@[fun_prop] theorem w502837 (a : Computable g) (b : Computable t) (e : Computable d) (f : Computable j)
    (h : Computable i) : Computable fun x => w511031 (g x) (t x) (d x) (j x) (i x) := by
  have k : Computable fun x => 2 * t x + 1 := w686899.add (w686899.mul (.const 2) b) (.const 1)
  exact w686899.w328574 (w686899.natCast (w162480 k (w162480 (w686899.pow k a) e f) h)) (w686899.natCast b)

@[fun_prop] theorem w563082 (a : Computable g) (b : Computable r) (e : Computable l) (f : Computable c)
    (h : Computable t) (k : Computable d) :
    Computable fun x => w733344 (g x) (r x) (l x) (c x) (t x) (d x) := by
  unfold w733344
  fun_prop

@[fun_prop] theorem w990270 (a : Computable g) (b : Computable r) (e : Computable l) (f : Computable c)
    (h : Computable t) (k : Computable d) :
    Computable fun x => w379932 (g x) (r x) (l x) (c x) (t x) (d x) := by
  unfold w379932
  fun_prop

@[fun_prop] theorem w315498 (a : Computable g) (b : Computable L) :
    Computable fun x => v159054 (g x) (L x) := by
  unfold v159054
  fun_prop

variable [Primcodable w340002] [w686899.w064767] {ζ : α → w340002}

@[fun_prop] theorem w869507 {z : α → ℤ} (a : Computable ζ) (b : Computable z) :
    Computable fun x => v116123 (ζ x) (z x) :=
  w686899.w307261 (w686899.w446065 a (w686899.v200066 b)) (w686899.w446065 (w686899.w389306 a) (w686899.v200066 (w686899.w360408 b)))

@[fun_prop] theorem w068911 (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (f : Computable c) (h : Computable t) (k : Computable L) :
    Computable fun x => w398963 (ζ x) (g x) (r x) (l x) (c x) (t x) (L x) := by
  have u : Computable fun y : α × ℕ => w733344 (g y.1) (r y.1) (l y.1) (c y.1) (t y.1) y.2 := by fun_prop
  have v : Computable fun y : α × ℕ => v116123 (ζ y.1) (w379932 (g y.1) (r y.1) (l y.1) (c y.1) (t y.1) y.2) := by
    fun_prop
  exact w686899.w408437 (w686899.map (by fun_prop) (w686899.v947633 (w686899.w432057 u (k.comp .fst)) v (.const 0)))

@[fun_prop] theorem w883423 (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (h : Computable t) (k : Computable L) :
    Computable fun x => v599993 (ζ x) (g x) (r x) (l x) (t x) (L x) := by
  have u : Computable fun y : α × ℕ => (List.range (l y.1)).map (v201174 (r y.1 ^ g y.1 * r y.1 ^ g y.1) y.2) :=
    w686899.map (by fun_prop) (by fun_prop)
  have v : Computable fun y : α × ℕ =>
    w398963 (ζ y.1) (g y.1) (r y.1) (l y.1) y.2 (v159054 (g y.1) (L y.1)) (L y.1) := by fun_prop
  exact w686899.v947633 (w686899.w487574 (w315498 a k) h) (w686899.map (by fun_prop) (u.pair v)) (.const [])

theorem w290059 (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (h : Computable t) : Computable fun x => w141433 (ζ x) (g x) (r x) (l x) (t x) := by
  have u : Computable fun y : (α × ℕ) × ℕ => v599993 (ζ y.1.1) (g y.1.1) (r y.1.1) (l y.1.1) (t y.1.1)
    (w733344 (g y.1.1) (r y.1.1) (l y.1.1) y.1.2 (t y.1.1) y.2) := by fun_prop
  exact w686899.v622743 (by fun_prop) (w686899.map (by fun_prop) u)

end

theorem w691311 {β : Type} {n : ℕ} {f : Fin n → β} {h : ℕ → β} (e : ∀ i : Fin n, h i = f i) :
    (List.range n).map h = List.ofFn f :=
  List.ext_getElem (by simp) fun i a _ => by simpa using e ⟨i, by simpa using a⟩

theorem v573796 {β : Type} [AddCommMonoid β] {n : ℕ} {f : Fin n → β} {h : ℕ → β}
    (e : ∀ i : Fin n, h i = f i) : ((List.range n).map h).sum = ∑ i, f i := by
  rw [w691311 e, List.sum_ofFn]

variable {g r l t : ℕ}

def e721402 (g r l : ℕ) : Fin ((r ^ g * r ^ g) ^ l) ≃ (Fin l → w529675 (Fin g) r) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (w899098 g r).symm)

theorem w018852 (c : Fin ((r ^ g * r ^ g) ^ l)) (j : Fin l) :
    v201174 (r ^ g * r ^ g) c j = w899098 g r (e721402 g r l c j) ∧
      ∀ i : Fin g, w845128 g r c j i = (e721402 g r l c j).1 i ∧ w841755 g r c j i = (e721402 g r l c j).2 i := by
  refine ⟨by simp [e721402, v201174], fun i => ⟨rfl, rfl⟩⟩

def w160708 (g t l : ℕ) (d : Fin (((2 * t + 1) ^ g) ^ l)) (j : Fin l) (i : Fin g) : ℤ := w511031 g t d j i

def w279451 (g l : ℕ) (t : ℤ) : Finset (Fin l → Fin g → ℤ) :=
  Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g => Finset.Icc (-t) t

theorem w321548 : Function.Injective (w160708 g t l) ∧ ∀ f, f ∈ w279451 g l t ↔ ∃ d, w160708 g t l d = f := by
  let E : Fin (((2 * t + 1) ^ g) ^ l) ≃ (Fin l → Fin g → Fin (2 * t + 1)) :=
    finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm)
  have e (d j i) : w160708 g t l d j i = (E d j i : ℤ) - t := rfl
  refine ⟨fun d d' h => E.injective (funext fun j => funext fun i => Fin.ext ?_), fun f => ⟨fun m => ?_, ?_⟩⟩
  · have := congrFun (congrFun h j) i
    rw [e, e] at this
    omega
  · simp only [w279451, Fintype.mem_piFinset, Finset.mem_Icc] at m
    refine ⟨E.symm fun j i => ⟨(f j i + t).toNat, by have := m j i; omega⟩, funext fun j => funext fun i => ?_⟩
    rw [e, E.apply_symm_apply]
    have := m j i
    dsimp only
    omega
  · rintro ⟨d, rfl⟩
    simp only [w279451, Fintype.mem_piFinset, Finset.mem_Icc, e]
    intro j i
    have := (E d j i).2
    omega

def v858588 (M : Fin g → Fin g → ℤ) : List (List ℤ) := List.ofFn fun i => List.ofFn (M i)

theorem w306880 : Function.Injective (v858588 (g := g)) := fun _ _ h =>
  funext fun i => List.ofFn_injective (congrFun (List.ofFn_injective h) i)

theorem w890863 (M : Fin g → Fin g → ℤ) : v159054 g (v858588 M) = (∑ i, M i i).toNat :=
  congrArg Int.toNat (v573796 fun i => by simp [v858588])

theorem w080250 (c : Fin ((r ^ g * r ^ g) ^ l)) (d : Fin (((2 * t + 1) ^ g) ^ l)) :
    w733344 g r l c t d = v858588 (v376252 (e721402 g r l c) (w160708 g t l d)) :=
  w691311 fun i => w691311 fun i' => v573796 fun j => by
    rw [((w018852 c j).2 i).1, ((w018852 c j).2 i').1]
    rfl

variable {k : Type} [Field k] (e : w340002 →+* k) (ζ : w340002)

theorem w733527 (z : ℤ) : e (v116123 ζ z) = e ζ ^ z := by
  rw [v116123, map_mul, map_pow, map_pow, map_inv₀]
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg <;> simp

theorem w579117 (c : Fin ((r ^ g * r ^ g) ^ l)) {M : Fin g → Fin g → ℤ} (h : ∑ i, M i i = t) :
    e (w398963 ζ g r l c t (v858588 M)) = row (e721402 g r l c) (e ζ) M := by
  rw [row, h, Finset.sum_filter, w398963, v573796 (f := fun d => _) fun _ => rfl, map_sum]
  refine Finset.sum_bij (fun d _ => w160708 g t l d) (fun d _ => (w321548.2 _).2 ⟨d, rfl⟩)
    (fun _ _ _ _ h => w321548.1 h) (fun f m => ((w321548.2 f).1 m).imp fun d h => ⟨Finset.mem_univ _, h⟩)
    fun d _ => ?_
  rw [w080250, apply_ite e, map_zero, w733527]
  refine if_congr w306880.eq_iff (congrArg (e ζ ^ ·) ?_) rfl
  exact v573796 fun j => v573796 fun i => by
    rw [((w018852 c j).2 i).1, ((w018852 c j).2 i).2]
    rfl

theorem w138100 (N : ℕ) (x : List ℕ → k) {M : Fin g → Fin g → ℤ} (h : 0 ≤ ∑ i, M i i) :
    ((v599993 ζ g r l N (v858588 M)).map fun t => x t.1 * e t.2).sum = 0 ↔ ((∑ i, M i i).toNat ≤ N →
      ∑ m : Fin l → w529675 (Fin g) r, x (List.ofFn fun j => w899098 g r (m j)) * row m (e ζ) M = 0) := by
  rw [v599993, w890863]
  split_ifs with c
  · rw [List.map_map, ← (e721402 g r l).sum_comp, imp_iff_right c]
    refine Eq.congr_left (v573796 fun c => ?_)
    rw [← w579117 e ζ c (Int.toNat_of_nonneg h).symm, ← w691311 fun j => (w018852 c j).1]
    rfl
  · simp [c]

theorem w079512 (m : Fin l → w529675 (Fin g) r) (f : Fin l → Fin g → ℤ) : 0 ≤ ∑ i, v376252 m f i i :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

end v844034

open v844034 in
theorem w397392 [Primcodable w340002] [w686899.w064767] :
    ∃ A : (w340002 × ℕ × ℕ) × ℕ × ℕ → List (List (List ℕ × w340002)), Computable A ∧
      ∀ (ζ : w340002) (g r l N : ℕ) (k : Type) [Field k] (e : w340002 →+* k) (x : List ℕ → k),
        (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x t.1 * e t.2).sum = 0) ↔
        ∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat ≤ N →
          ∑ m : Fin l → w529675 (Fin g) r, x (List.ofFn fun j => w899098 g r (m j)) * row m (e ζ) M = 0 := by
  refine ⟨fun p => w141433 p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2, w290059 (w686899.v206528 .fst) (w686899.v206528 (w686899.snd .fst))
    (w686899.snd (w686899.snd .fst)) (w686899.v206528 .snd) (w686899.snd .snd), fun ζ g r l N k _ e x => ?_⟩
  simp only [w141433, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨fun h M b => ?_, ?_⟩
  · by_contra n
    obtain ⟨m, -, n'⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    obtain ⟨f, u, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul n')
    obtain ⟨u, rfl⟩ := Finset.mem_filter.1 u
    obtain ⟨c, rfl⟩ := (e721402 g r l).surjective m
    obtain ⟨d, rfl⟩ := ((w321548 (t := N)).2 f).1 (by
      simp only [w279451, Fintype.mem_piFinset, Finset.mem_Icc] at u ⊢
      intro j i
      have := u j i
      omega)
    exact n ((w138100 e ζ N x (w079512 _ _)).1 (h _ ⟨c, c.2, d, d.2, by rw [w080250]⟩) b)
  · rintro h _ ⟨c, a, d, b, rfl⟩
    rw [w080250 ⟨c, a⟩ ⟨d, b⟩]
    exact (w138100 e ζ N x (w079512 _ _)).2 (h _)

end w357067.K

end
