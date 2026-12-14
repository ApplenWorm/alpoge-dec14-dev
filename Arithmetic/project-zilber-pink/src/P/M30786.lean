module

public import P.M91999

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w773256
open v746865

variable {A : v746865}

def w153885 (u : v463352 A) (h : ℝ) : Prop :=
  ∃ (μ : Type) (_ : Fintype μ) (U : μ → A.M.Sub Unit) (hU : ∀ j, U j ∈ A.v160903),
    v500975 (w904492.w264436 U) (w739496 fun j => w819018 (hU j)) = u ∧
      ∑ j, Real.binEntropy (w322504.w553964 (U j)) = h

theorem w153885.v665726 : w153885 (0 : v463352 A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, (·.elim), w484337 _, by simp⟩

theorem w153885.v791119 {U : A.M.Sub Unit} (hU : U ∈ A.v160903) :
    w153885 (v500975 U (w819018 hU)) (Real.binEntropy (w322504.w553964 U)) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => hU,
    w987675 (v747052.Sub.ext fun _ => by rw [w904492.w380618, Unique.forall_iff]) _ _, by simp⟩

theorem w153885.add {u u' : v463352 A} {h h' : ℝ} (hu : w153885 u h) (hu' : w153885 u' h') :
    w153885 (u + u') (h + h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.forall.2 ⟨hU, hU'⟩,
    w987675 (w773256.w558624 U U') _ _, Fintype.sum_sum_type _⟩

theorem w153885.v246168 {u : v463352 A} {h : ℝ} (hu : w153885 u h) (n : ℕ) : w153885 (n • u) (n * h) := by
  induction n with
  | zero => simpa using w153885.v665726
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu

theorem v522024.v681796 {a b u t : v463352 A} {v h : ℝ} (w825371 : v522024 a b v) (hu : w153885 u h)
    (e : b + u = a + t) : v ≤ h := by
  obtain ⟨p, rfl, rfl, w573381⟩ := w825371
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using v463352.v777704 with | _ θ T hT
  obtain ⟨f, hf⟩ := w001036.1 e
  have hc := (⟨p.S, p.word, p.g, p.inj, Real.log p.R, fun k i hk => by
    refine Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 hk)) ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast p.bound k i, U, hU, T, f, hf⟩ : v039129 A _ _ _ _ _).w802280
  simp only [v039129.w464261] at hc
  simp only [v477383.val] at w573381
  linarith

theorem w021708 {M : Type*} [AddCommMonoid M] {x y c : M} (e : x + c = y + c)
    (n : ℕ) : n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, add_right_comm, ih, add_assoc, add_comm c x, e, ← add_assoc]

theorem v522024.w739848 {a b u t c : v463352 A} {v h : ℝ} (w825371 : v522024 a b v) (hu : w153885 u h)
    (e : b + u + c = a + t + c) : v ≤ h := by
  obtain ⟨w, hw⟩ := v522024.v419109 c
  have key (n : ℕ) : n * v + w ≤ n * h := by
    refine ((w825371.v246168 n).add hw).v681796 (hu.v246168 n) (t := n • t) ?_
    have := w021708 e n
    rw [nsmul_add, nsmul_add] at this
    convert this using 1 <;> abel
  by_contra hlt
  push_neg at hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w / (v - h))
  rw [div_lt_iff₀ (sub_pos.2 hlt), mul_sub] at hn
  linarith [key n]

abbrev w265480 (A : v746865) : Type 1 := Algebra.GrothendieckAddGroup (v463352 A)
abbrev w779923 : v463352 A →+ w265480 A := Algebra.GrothendieckAddGroup.of

theorem w102192 {a b : v463352 A} : w779923 a = w779923 b ↔ ∃ c, a + c = b + c :=
  (AddLocalization.addMonoidOf ⊤).eq_iff_exists.trans
    ⟨fun ⟨c, h⟩ => ⟨c, by rwa [add_comm, add_comm b]⟩,
      fun ⟨c, h⟩ => ⟨⟨c, AddSubmonoid.mem_top c⟩, by rwa [add_comm, add_comm _ b]⟩⟩

def w033497 (x : w265480 A) (γ : ℝ) : Prop :=
  ∃ a b u t v h, v522024 a b v ∧ w153885 u h ∧ x = w779923 b + w779923 u - (w779923 a + w779923 t) ∧ γ ≤ v - h

theorem w033497.v665726 : w033497 (0 : w265480 A) 0 :=
  ⟨0, 0, 0, 0, 0, 0, v522024.v665726, w153885.v665726, by simp, by simp⟩

theorem w033497.add {x y : w265480 A} {γ δ : ℝ} (hx : w033497 x γ) (hy : w033497 y δ) :
    w033497 (x + y) (γ + δ) := by
  obtain ⟨a, b, u, t, v, h, w825371, hu, rfl, hγ⟩ := hx
  obtain ⟨a', b', u', t', v', h', w704327, hu', rfl, hδ⟩ := hy
  exact ⟨a + a', b + b', u + u', t + t', v + v', h + h', w825371.add w704327, hu.add hu',
    by simp only [map_add]; abel, by linarith⟩

theorem w033497.v246168 {x : w265480 A} {γ : ℝ} (hx : w033497 x γ) (n : ℕ) : w033497 (n • x) (n * γ) := by
  induction n with
  | zero => simpa using w033497.v665726
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx

theorem w033497.v847465 {a b : v463352 A} {v : ℝ} (h : v522024 a b v) : w033497 (w779923 b - w779923 a) v :=
  ⟨a, b, 0, 0, v, 0, h, w153885.v665726, by simp, by simp⟩

theorem w033497.w215328 {u : v463352 A} {h : ℝ} (hu : w153885 u h) : w033497 (w779923 u) (-h) :=
  ⟨0, 0, u, 0, 0, h, v522024.v665726, hu, by simp, by simp⟩

theorem w033497.v480196 (t : v463352 A) : w033497 (-w779923 t) 0 :=
  ⟨0, 0, 0, t, 0, 0, v522024.v665726, w153885.v665726, by simp, by simp⟩

theorem w033497.v700095 {γ : ℝ} (h : w033497 (0 : w265480 A) γ) : γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h', w825371, hu, e, hγ⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, w102192] at e
  obtain ⟨c, hc⟩ := e
  linarith [w825371.w739848 hu hc]

end w357961.w773256
