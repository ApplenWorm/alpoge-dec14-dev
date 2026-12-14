module

public import P.M90152
public import P.M20230
public import P.M96664

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w711531
open w903466 w904492 v747052 w322504
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w583466 {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    w553964 (S ⊓ T) = w553964 S * w553964 T := by
  have inj : ∀ x, v089970 M.W (w996693 K fun _ : Unit × Unit => ()) x = 0 → x = 0 := fun x hx =>
    funext fun _ => congrFun ((w491894 _ x).symm.trans hx) ((), ())
  rw [← h S T (.gen hS) (.gen hT), ← w395118 _ inj]
  refine congrArg _ (Sub.ext fun x => Sub.w708436.trans (Iff.trans ⟨?_, fun hx => ?_⟩ w851346.symm))
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun _ => hy.1, fun _ => hy.2⟩
  · exact ⟨fun _ => x ((), ()), ⟨hx.1 (), hx.2 ()⟩, rfl⟩

theorem w211319 (U : M.Sub Unit) : w327685 (w560912.v777704 U : M.F) 1 := by
  refine ⟨fun a => ?_, w560912.w810909 U (by norm_num), w560912.w768250 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [w560912.w340612, h₀, h₁]

theorem w497949 (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    v089970 M.W (w781849 (v749107 v) 2) (v089970 M.W (w741098 (w004295 v) 2) y) = fun _ => c • y 0 := by
  refine ⟨v.elim (-1) fun _ => 1, by cases v <;> simp, fun y => funext fun _ => ?_⟩
  rw [w240270, w911748]
  cases v <;> simp [w830422, w781849, w004295, v749107]

theorem w693110 {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (w781849 (v749107 v) 2) ≤ U) :
    X ≤ (w264436 fun j : Fin 2 => (w560912.v777704 U).step ((1 : ℕ) - j)).map (w741098 (w004295 v) 2) := by
  intro x hx
  obtain ⟨c, hc, ev⟩ := w497949 (M := M) v
  have unit := (w879700 (g := w004295 v) (by simp [w554659]) 2).isUnit
  have e : v089970 M.W (w741098 (w004295 v) 2) (v089970 M.W (w741098 (w004295 v) 2)⁻¹ x) = x := by
    rw [w240270, Matrix.mul_nonsing_inv _ unit, v834731]
  refine ⟨_, (w380618 _ _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩), e⟩
  · have := U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩)
    rw [← e, ev] at this
    simpa [w560912.w470132, Pi.smul_def, hc] using this
  · simp [w560912.w810909]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem w503504 (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (w781849 (v749107 v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (w781849 (v749107 s) 2) ≤ (w926984 p N (fun v => w560912.v777704 (Λ v)) s).step (N.card - 1) := by
  set D := w272594 N (fun v => w560912.v777704 (Λ v)) 1
  have idx : D.v498322 (N.card - 1) = 2 := by
    have : D.w492462 = N.card := by simp [D, v999155.w492462, w272594]
    rw [v999155.v498322, this, Int.ceil_sub_one, Int.ceil_natCast]
    omega
  rw [w248261 p N _ s fun v _ => w211319 (Λ v), w674138, v999155.w567093, idx, D.w515711 2 (w420380 s)]
  refine Sub.v146988 _ (le_trans (le_iInf fun v => ?_) (D.w194391 le_rfl))
  simpa only [D, w272594, (w211319 _).w381057] using w693110 (h _ (N.equivFin.symm v).2)

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

def w719275 (M : w322504.{0} K) : (w284285 M).Sub (Fin 2) :=
  (flat (M := M.tov747052)).symm (Sub.v345744 (fun q : Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)

def v532100 (M : w322504.{0} K) (s : OnePoint K) : (w284285 M).Sub Unit := (w719275 M).map (w781849 (v749107 s) 2)

def v821038 (s : OnePoint K) : Fin 2 → K := ![(v749107 s).2, (v749107 s).1]

theorem w843598 {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (v532100 M s).1 ↔ ∃ w : M.W, x = fun _ k => v821038 s k • w := by
  have ev : ∀ (y : Fin 2 → Fin 2 → M.W) (w : M.W), ((fun q : Fin 2 × Fin 2 => y q.1 q.2) =
      fun q => (if q.1 = q.2 then (1 : K) else 0) • w) →
      v089970 (Fin 2 → M.W) (w781849 (v749107 s) 2) y = fun _ k => v821038 s k • w := fun y w e => by
    funext _ k
    have := fun i => congrFun e (i, k)
    fin_cases k <;> simp_all [w830422, w781849, v821038]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, -, e⟩ := Sub.w972515.1 (w542783.1 hy)
    exact ⟨w, ev y w e⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fun i k => (if i = k then (1 : K) else 0) • w, w542783.2 (Sub.w972515.2 ⟨w, trivial, rfl⟩),
      ev _ w rfl⟩

theorem w138773 {s s' : OnePoint K} (h : s ≠ s') : v821038 s 0 * v821038 s' 1 - v821038 s 1 * v821038 s' 0 ≠ 0 := by
  cases s <;> cases s' <;> simp_all [v821038, v749107, sub_eq_zero, eq_comm]

theorem w097359 {s s' : OnePoint K} (h : s ≠ s') : v532100 M s ⊓ v532100 M s' = ⊥ := bot_unique fun x hx => by
  obtain ⟨w, rfl⟩ := w843598.1 hx.1
  obtain ⟨w', e⟩ := w843598.1 hx.2
  have : (v821038 s 0 * v821038 s' 1 - v821038 s 1 * v821038 s' 0) • w = 0 := by
    rw [sub_smul, mul_comm, mul_comm (v821038 s 1), mul_smul, mul_smul, congrFun₂ e () 0, congrFun₂ e () 1,
      smul_comm, sub_self]
  obtain rfl := (smul_eq_zero_iff_right (w138773 h)).1 this
  exact Sub.v860310.2 (funext fun _ => funext fun _ => smul_zero _)

theorem w289895 (hM : M.v296260 = 1) (s : OnePoint K) : w553964 (v532100 M s) = 1 / 2 := by
  have e : flat (M := M.tov747052) (κ := Fin 2) (v532100 M s) = Sub.v345744 (fun q => v821038 s q.2) ⊤ := Sub.ext fun x => by
    refine w799330.trans (w843598.trans (Iff.trans ?_ Sub.w972515.symm))
    exact exists_congr fun w => ⟨fun h => ⟨trivial, funext fun q => congrFun₂ h q.1 q.2⟩, fun h => by rw [h.2]⟩
  refine (w909077 (v532100 M s)).trans ?_
  rw [e, Sub.v345744, w395118, ← w322504.v296260, hM]
  intro x hx
  obtain ⟨k, hk⟩ : ∃ k, v821038 s k ≠ 0 := by cases s <;> simp [v821038, v749107]
  exact funext fun _ => by simpa [w830422, hk] using congrFun hx ((), k)

theorem w624788 (hM : M.v296260 = 1) : (w284285 M).v296260 = 1 := by
  rw [w322504.v296260, ← (w987627 M).w922136, w056045, ← w322504.v296260, hM]

theorem w179887 (f : Module.End K M.W) (s : OnePoint K) : (v532100 M s).v240138 (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := w843598.1 hx
  exact w843598.2 ⟨f w, funext fun _ => funext fun k => f.map_smul _ _⟩
end w357961.w080701.w711531
