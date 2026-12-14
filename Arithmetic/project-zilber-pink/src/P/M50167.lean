import P.M40728
import P.M95547
import P.M32523
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w231710
open Matrix Complex w810138 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type}

abbrev w785210 (g M : ℕ) := MvPolynomial (Option (Fin 4 × w529675 g M)) ℚ
def w632181 (τ : w300491 g) (c₀ : w529675 g M) (𝒟 : w529675 g M → w529675 g M → w529675 g M → w785210 g M) (W : w529675 g M → w785210 g M) : Prop :=
  ∀ c₁ z v, w317680 M τ c₁ z ≠ 0 → (∀ c, v974390 M τ c₁ z v c =
    ∑ b, aeval (w500984 (w882505 M) (v455516 M c₀ τ) 0 fun e => w317680 M τ e z / w317680 M τ c₁ z) (𝒟 c₁ c b) * v974390 M τ c₀ 0 v b) ∧
    v720774 M τ c₁ z v - v720774 M τ c₀ 0 v = aeval (w500984 (w882505 M) (v455516 M c₀ τ) (v974390 M τ c₀ 0 v) fun e => w317680 M τ e z / w317680 M τ c₁ z) (W c₁)
theorem w453208 {ι : Type} [Fintype ι] (a : ι → ℂ) (e : ι → ℤ) (h : ∑ o, e o = 0) {n : ℂ} (hn : n ≠ 0) :
    ∏ o, (a o / n) ^ e o = ∏ o, a o ^ e o := by
  classical
  have : ∀ t : Finset ι, ∏ o ∈ t, n ^ e o = n ^ ∑ o ∈ t, e o := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hn, ih]
  simp only [div_zpow, Finset.prod_div_distrib, this, h, zpow_zero, div_one]
theorem v232445 {ι A : Type} [Fintype ι] [CommRing A] (e : ι → ℤ) (h : ∑ o, e o = 0) (a : ι → A) (b : A) :
    ∑ o, (e o : A) * (a o - b) = ∑ o, (e o : A) * a o := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Int.cast_sum, h, Int.cast_zero, zero_mul, sub_zero]
theorem w148075 {𝒰 : Ultrafilter ℕ} (a : ℕ → ℂ) : v387176 𝒰 a⁻¹ = (v387176 𝒰 a)⁻¹ := rfl
theorem w515550 {𝒰 : Ultrafilter ℕ} (x : ℕ → ℂ) (n : ℤ) : v387176 𝒰 (x ^ n) = v387176 𝒰 x ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, w148075, map_pow]
theorem w744861 {𝒰 : Ultrafilter ℕ} {a : ℕ → ℂ} (h : ∀ m, a m ≠ 0) : v387176 𝒰 a ≠ 0 := fun e =>
  let ⟨m, hm⟩ := (Germ.coe_eq.1 e).exists
  h m hm
theorem w118701 {𝒰 : Ultrafilter ℕ} {ι : Type} [Fintype ι] (a b : ι → ℕ → ℂ) :
    v387176 𝒰 (fun m => ∑ i, a i m * b i m) = ∑ i, v387176 𝒰 (a i) * v387176 𝒰 (b i) := by
  simp only [← map_mul, ← map_sum]
  exact congrArg _ (funext fun m => (Finset.sum_apply m _ fun i => a i * b i).symm)
theorem w369612 {𝒰 : Ultrafilter ℕ} {ι : Type} [Fintype ι] (e : ι → ℤ) (b : ι → ℕ → ℂ) :
    v387176 𝒰 (fun m => ∑ i, e i * b i m) = ∑ i, e i * v387176 𝒰 (b i) :=
  (w118701 (fun i => (e i : ℕ → ℂ)) b).trans (by simp only [map_intCast])
theorem w698789 {𝒰 : Ultrafilter ℕ} {C : Type} (ζ : ℕ → ℂ) (u p q : ℕ → C → ℂ) (P : MvPolynomial (Option (Fin 4 × C)) ℚ) :
    v387176 𝒰 (fun m => aeval (w500984 (ζ m) (u m) (p m) (q m)) P) =
      aeval (w500984 (v387176 𝒰 ζ) (fun c => v387176 𝒰 (u · c)) (fun c => v387176 𝒰 (p · c)) fun c => v387176 𝒰 (q · c)) P := by
  rw [← w721746 (v387176 𝒰) w148075, ← w864188]
  exact congrArg _ (funext fun m => congrArg (aeval · P) (w721746 (fun a : ℕ → ℂ => a m) (fun _ => rfl) ζ
    (fun c m => u m c) (fun c m => p m c) fun c m => q m c).symm)
theorem w775562 {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
    {δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)} {C : Type} {ζ : ℂ} {u p : ℕ → C → ℂ}
    {q : ℂ → ℕ → C → ℂ} (a : δ (v387176 𝒰 fun _ => ζ) = 0) (b : ∀ c, δ (v387176 𝒰 (u · c)) = 0 ∧ δ (v387176 𝒰 (u · c))⁻¹ = 0)
    (c : ∀ c, δ (v387176 𝒰 (p · c)) = 0) (d : ∀ c, (fun s m => q s m c) ∈ w062698 δ) (i) :
    (fun s m => w500984 ζ (u m) (p m) (q s m) i) ∈ w062698 δ := by
  rcases i with _ | ⟨i, e⟩
  · exact (w282048 a :)
  · fin_cases i
    exacts [(w282048 (b e).1 :), (w282048 (a := (u · e)⁻¹) (b e).2 :), (w282048 (c e) :), d e]

variable {S : w334845} [Fintype X]
structure w528174 (D : w704127 S (w570889 r) (w529675 g M) X) (T : ℕ → w300491 (g + r)) (𝒟 : w529675 g M → w529675 g M → w529675 g M → w785210 g M) : Prop where
  mem : ∀ m, T m ∈ w982834 g r
  ne : ∀ m o, w228282.co M (T m) (o, D.c₀ o) ≠ 0
  x : ∀ o c m, (D.x o c m : ℂ) = w902116 D.c₀ D.e (T m) (.inl (o, c))
  l : ∀ χ m, (D.l χ m : ℂ) = w902116 D.c₀ D.e (T m) (.inr χ)
  sum : ∀ χ, ∑ o, D.e χ o = 0
  ζ : ∀ m, (D.ζ m : ℂ) = w882505 M
  u : ∀ c m, (D.u c m : ℂ) = v455516 M (D.c₀ none) (v918804 (T m)) c
  A : ∀ m o w b, v974390 M (v918804 (T m)) (D.c₀ none) 0 w b = ∑ c, D.A o b c m * v974390 M (v918804 (T m)) (D.c₀ o) (w226452 (T m) o) w c
  w636601 : ∀ m, w632181 (v918804 (T m)) (D.c₀ none) 𝒟 D.W
  w220534 : w721260 S D.ζ ∈ D.k₀ ∧ ∀ c, w721260 S (D.u c) ∈ D.k₀
def w253276 {D : w704127 S (w570889 r) (w529675 g M) X} (T : ℕ → w300491 (g + r)) (δ : D.w132905) (Δ : ℕ → w300491 (g + r)) : Prop :=
  (∀ m, (Δ m).IsSymm ∧ v918804 (Δ m) = 0) ∧ ∀ j j' : w247873 g r M, (∀ m, w228282.co M (T m) j' ≠ 0) →
    (fun s m => w228282.co M (w754461 (T m) (Δ m) 0 s) j / w228282.co M (w754461 (T m) (Δ m) 0 s) j') ∈ w062698 δ
def w759575 (g M : ℕ) : Prop := ∀ r (𝒰 : Ultrafilter ℕ) (T : ℕ → w300491 (g + r)) (w173161 : ℕ → w247873 g r M × w247873 g r M → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)), (∀ m, T m ∈ w982834 g r) →
  (∀ j, δ (fun m => w022064 (w228282.co M (T m)) j : ℕ → ℂ) = (fun m => w173161 m j : ℕ → ℂ)) →
  (∀ c c' m, w173161 m ((none, c), (none, c')) = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ Δ : w300491 (g + r), Δ.IsSymm ∧ v918804 Δ = 0 ∧
    ∀ j, w228282.co M (T m) j.2 ≠ 0 → HasDerivAt (fun s : ℂ => w022064 (w228282.co M (T m + s • Δ)) j) (w173161 m j) 0
theorem w254167 {z : w492462 S} {f : ℕ → ℂ} (h : ∀ m, (z m : ℂ) = f m) : w721260 S z = v387176 S.𝒰 f := congrArg (v387176 S.𝒰) (funext h)
def w169090 (M : ℕ) (T Δ : w300491 (g + r)) (c : w529675 g M) (o : w570889 r) (a s : ℂ) : ℂ :=
  w544176 M (v918804 T) c (w226452 T o) (w226452 Δ o) s + 2 * Real.pi * I * (v546566 Δ o + 2 * s * a)
theorem w399632 {T Δ : w300491 (g + r)} {S : w300491 r} (hT : T ∈ w982834 g r) (hΔ : Δ.IsSymm ∧ v918804 Δ = 0) (hS : S.IsSymm) {s : ℂ}
    {o : w570889 r} {c : w529675 g M} (h : w317680 M (v918804 T) c (w226452 T o + s • w226452 Δ o) ≠ 0) :
    HasDerivAt (fun s => w228282.co M (w754461 T Δ S s) (o, c)) (w228282.co M (w754461 T Δ S s) (o, c) * w169090 M T Δ c o (v385319 S o) s) s := by
  simp only [fun s => (w329186 (M := M) hT hΔ.1 hΔ.2 hS s).2]
  exact w448108 hT.2 _ _ h _ _ _
theorem w990285 {T Δ : w300491 (g + r)} {S : w300491 r} (hT : T ∈ w982834 g r) (hΔ : Δ.IsSymm ∧ v918804 Δ = 0) (hS : S.IsSymm) (s : ℂ)
    (o : w570889 r) (c c' : w529675 g M) : w228282.co M (w754461 T Δ S s) (o, c) / w228282.co M (w754461 T Δ S s) (o, c') =
      w317680 M (v918804 T) c (w226452 T o + s • w226452 Δ o) / w317680 M (v918804 T) c' (w226452 T o + s • w226452 Δ o) := by
  rw [(w329186 hT hΔ.1 hΔ.2 hS s).2, (w329186 hT hΔ.1 hΔ.2 hS s).2, mul_div_mul_right _ _ (w994896.w714227 _)]

namespace w528174
variable {D : w704127 S (w570889 r) (w529675 g M) X} {T : ℕ → w300491 (g + r)} {𝒟 : w529675 g M → w529675 g M → w529675 g M → w785210 g M} (L : w528174 D T 𝒟)
include L
theorem w286277 {m o} {c : w529675 g M} : w317680 M (v918804 (T m)) c (w226452 (T m) o) ≠ 0 ↔ w228282.co M (T m) (o, c) ≠ 0 := by
  rw [w210605 (L.mem m).1, mul_ne_zero_iff_right (w994896.w714227 _)]
theorem v588512 {m o} {c : w529675 g M} : D.x o c m ≠ 0 ↔ w228282.co M (T m) (o, c) ≠ 0 := by
  rw [← div_ne_zero_iff.trans (and_iff_left (L.ne m o)), ← show _ = _ / _ from L.x o c m]
  exact ZeroMemClass.coe_eq_zero.not.symm
theorem w719675 (o c c' m) : ((D.x o c' m / D.x o c m : S.k m) : ℂ) = w228282.co M (T m) (o, c') / w228282.co M (T m) (o, c) :=
  (map_div₀ (algebraMap (S.k m) ℂ) _ _).trans
    ((congrArg₂ (· / ·) (L.x o c' m) (L.x o c m)).trans (div_div_div_cancel_right₀ (L.ne m o) _ _))
theorem w760160 (o c c' m) : ((D.x o c' m / D.x o c m : S.k m) : ℂ) =
    w317680 M (v918804 (T m)) c' (w226452 (T m) o) / w317680 M (v918804 (T m)) c (w226452 (T m) o) := by
  rw [L.w719675, w210605 (L.mem m).1, w210605 (L.mem m).1, mul_div_mul_right _ _ (w994896.w714227 _)]
theorem v122109 (o) : D.x o (D.c₀ o) = 1 := funext fun m => Subtype.ext ((L.x o _ m).trans (div_self (L.ne m o)))
theorem v699322 (o c) : D.x o c / D.x o (D.c₀ o) = D.x o c := by rw [L.v122109, div_one]
theorem v075571 (tan : w759575 g M) (δ : D.w132905) : ∃ Δ, w253276 T δ Δ := by
  have h1 : ∀ j : w247873 g r M × w247873 g r M, ∃ d : ℕ → ℂ, δ (v387176 S.𝒰 fun m => w022064 (w228282.co M (T m)) j) = v387176 S.𝒰 d ∧
      (j.1.1 = none → j.2.1 = none → d = 0) := fun j => by
    by_cases h : j.1.1 = none ∧ j.2.1 = none
    · obtain ⟨⟨o, c⟩, o', c'⟩ := j
      obtain ⟨rfl, rfl⟩ : o = none ∧ o' = none := h
      refine ⟨0, (w704127.w484959 δ ?_).trans (map_zero _).symm, fun _ _ => rfl⟩
      rw [← w254167 (z := D.u c / D.u c') fun m => ?_, w971875]
      · exact div_mem (L.w220534.2 c) (L.w220534.2 c')
      · have := L.ne m none
        rw [w022064, w521492 (L.mem m).1, w521492 (L.mem m).1]
        rw [w521492 (L.mem m).1] at this
        exact (map_div₀ (algebraMap (S.k m) ℂ) _ _).trans
          ((congrArg₂ (· / ·) (L.u c m) (L.u c' m)).trans (div_div_div_cancel_right₀ this _ _))
    · obtain ⟨d, hd⟩ := Quot.exists_rep (δ (v387176 S.𝒰 fun m => w022064 (w228282.co M (T m)) j))
      exact ⟨d, hd.symm, fun a b => absurd ⟨a, b⟩ h⟩
  choose d h1 h2 using h1
  obtain ⟨Δ, a, b⟩ := w661483 (P := fun Δ : w300491 (g + r) => Δ.IsSymm ∧ v918804 Δ = 0)
    ((tan r S.𝒰 T (fun m j => d j m) (δ.restrictScalars ℤ) L.mem h1 fun c c' m => congrFun (h2 _ rfl rfl) m).mono
      fun m ⟨Δ, p, q, t⟩ => ⟨Δ, ⟨p, q⟩, t⟩)
  refine ⟨Δ, a, fun j j' hj => ⟨d (j, j'), ?_, b.mono fun m hm => ?_⟩⟩
  · simp only [w486723]
    exact h1 (j, j')
  · simp only [w621950]
    exact hm (j, j') (hj m)
variable {δ : D.w132905} {Δ : ℕ → w300491 (g + r)} (G : w253276 T δ Δ)
include G
theorem w329783 (o) {c₁ : w529675 g M} (h : ∀ m, w228282.co M (T m) (o, c₁) ≠ 0) (c) : (fun s m =>
    w317680 M (v918804 (T m)) c (w226452 (T m) o + s • w226452 (Δ m) o) / w317680 M (v918804 (T m)) c₁ (w226452 (T m) o + s • w226452 (Δ m) o)) ∈ w062698 δ := by
  simpa only [fun m => w990285 (M := M) (L.mem m) (G.1 m) isSymm_zero] using G.2 (o, c) (o, c₁) h
theorem v608009 (o) {c₁ : w529675 g M} (h : ∀ m, w228282.co M (T m) (o, c₁) ≠ 0) (c) : δ (w721260 S (D.x o c / D.x o c₁)) =
    v387176 S.𝒰 fun m => v974390 M (v918804 (T m)) c₁ (w226452 (T m) o) (w226452 (Δ m) o) c := by
  have := w194181 (L.w329783 G o h c) (.of_forall fun m => w764824 (L.mem m).2 _ _ (s := 0)
    (by rw [zero_smul, add_zero]; exact L.w286277.2 (h m)) c)
  simp only [zero_smul, add_zero] at this
  exact (congrArg δ (w254167 (L.w760160 o c₁ c))).trans this
theorem w586940 (o c) : δ (w721260 S (D.x o c)) = v387176 S.𝒰 fun m => v974390 M (v918804 (T m)) (D.c₀ o) (w226452 (T m) o) (w226452 (Δ m) o) c := by
  rw [← L.v608009 G o (L.ne · o), L.v699322]
theorem v407895 (o b) : D.w131897 δ o b = v387176 S.𝒰 fun m => v974390 M (v918804 (T m)) (D.c₀ none) 0 (w226452 (Δ m) o) b := by
  simp only [w704127.w131897, L.w586940 G, fun m => L.A m o]
  exact (w118701 (fun c m => (D.A o b c m : ℂ)) _).symm
theorem v752736 (o) {c : w529675 g M} (h : ∀ m, w228282.co M (T m) (o, c) ≠ 0) : D.w043171 δ o c = v387176 S.𝒰 fun m =>
    v720774 M (v918804 (T m)) c (w226452 (T m) o) (w226452 (Δ m) o) - v720774 M (v918804 (T m)) (D.c₀ none) 0 (w226452 (Δ m) o) := by
  rw [funext fun m => (L.w636601 m c _ (w226452 (Δ m) o) (L.w286277.2 (h m))).2, w698789, w704127.w043171, w254167 L.ζ, funext (L.v407895 G o),
    funext fun e => w254167 (L.u e), funext fun e => w254167 (z := D.x o e / D.x o c) (L.w760160 o c e)]
theorem w630743 (o c) : δ (w721260 S (D.x o c)) = ∑ b, aeval (w500984 (w721260 S D.ζ) (fun e => w721260 S (D.u e)) (fun _ => 0)
    fun e => w721260 S (D.x o e)) (𝒟 (D.c₀ o) c b) * D.w131897 δ o b := by
  rw [L.w586940 G, funext fun m => (L.w636601 m _ _ (w226452 (Δ m) o) (L.w286277.2 (L.ne m o))).1 c, w118701]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [w698789, L.v407895 G, w254167 L.ζ, funext fun e => w254167 (L.u e),
    funext fun e => (congrArg (w721260 S) (L.v699322 o e)).symm.trans (w254167 (L.w760160 o _ e))]
  rfl
theorem w937316 (o) (p : ℕ → w529675 g M → ℂ) (hp : ∀ c, δ (v387176 S.𝒰 (p · c)) = 0) (i) : (fun s m =>
    w500984 (w882505 M) (v455516 M (D.c₀ none) (v918804 (T m))) (p m) (fun e => w317680 M (v918804 (T m)) e (w226452 (T m) o + s • w226452 (Δ m) o) /
      w317680 M (v918804 (T m)) (D.c₀ o) (w226452 (T m) o + s • w226452 (Δ m) o)) i) ∈ w062698 δ := by
  have a : v387176 S.𝒰 (fun _ => w882505 M) ∈ D.k₀ := by rw [← w254167 L.ζ]; exact L.w220534.1
  have b : ∀ e, v387176 S.𝒰 (fun m => v455516 M (D.c₀ none) (v918804 (T m)) e) ∈ D.k₀ := fun e => by
    rw [← w254167 (L.u e)]; exact L.w220534.2 e
  exact w775562 (w704127.w484959 δ a) (fun e => ⟨w704127.w484959 δ (b e), w704127.w484959 δ (inv_mem (b e))⟩) hp (L.w329783 G o (L.ne · o)) i
theorem w367541 (h0 : ∀ o b, δ (D.w131897 δ o b) = 0) (o) {c : w529675 g M} (h : ∀ m, w228282.co M (T m) (o, c) ≠ 0) :
    δ (D.v231836 δ (D.x o c)) = D.w043171 δ o c - D.w043171 δ o (D.c₀ o) := by
  have t := mul_mem (L.w329783 G o h (D.c₀ o)) (sum_mem (t := Finset.univ) fun b _ => mul_mem
    (w646262 (L.w937316 G o 0 fun _ => map_zero δ) (𝒟 (D.c₀ o) c b)) (w282048 (L.v407895 G o b ▸ h0 o b)))
  have z : ∀ m {c : w529675 g M}, w228282.co M (T m) (o, c) ≠ 0 → w317680 M (v918804 (T m)) c (w226452 (T m) o + (0 : ℂ) • w226452 (Δ m) o) ≠ 0 :=
    fun m c h => by rw [zero_smul, add_zero]; exact L.w286277.2 h
  have := w194181 t (.of_forall fun m => ((w702348 (L.mem m).2 _ _ (z m (h m))).sub
    (w702348 (L.mem m).2 _ _ (z m (L.ne m o)))).congr_of_eventuallyEq (by
      filter_upwards [w584159 (L.mem m).2 _ (w226452 (Δ m) o) (L.w286277.2 (h m)),
        w584159 (L.mem m).2 _ (w226452 (Δ m) o) (L.w286277.2 (L.ne m o))] with s a b
      refine Eq.trans ?_ (w004481 (L.mem m).2 _ _ b a)
      simp only [Pi.mul_apply, Finset.sum_apply, inv_div]
      exact congrArg (_ * ·) ((L.w636601 m _ _ _ b).1 c).symm))
  rw [L.v752736 G o h, L.v752736 G o (L.ne · o), ← map_sub, w704127.v231836, L.w586940 G, ← L.v699322 o c,
    w254167 (z := D.x o c / D.x o (D.c₀ o)) (L.w760160 o _ c), ← w148075, ← map_mul]
  refine (congrArg δ (congrArg _ (funext fun m => ?_))).trans (this.trans (congrArg _ (funext fun m => ?_)))
  · simp only [Pi.mul_apply, Finset.sum_apply, Pi.inv_apply, inv_div, zero_smul, add_zero]
    exact congrArg (_ * ·) ((L.w636601 m _ _ _ (L.w286277.2 (L.ne m o))).1 c)
  · simp only [Pi.sub_apply, zero_smul, add_zero]
    exact (sub_sub_sub_cancel_right _ _ _).symm
theorem v231836 (χ) : D.v231836 δ (D.l χ) = ∑ o, D.e χ o * v387176 S.𝒰 fun m =>
    w169090 M (T m) (Δ m) (D.c₀ o) o 0 0 - w169090 M (T m) (Δ m) (D.c₀ none) none 0 0 := by
  have e : w721260 S (D.l χ) = 1 * ∏ o, v387176 S.𝒰
      (fun m => w228282.co M (T m) (o, D.c₀ o) / w228282.co M (T m) (none, D.c₀ none)) ^ D.e χ o := by
    simp only [one_mul, ← w515550, ← map_prod]
    exact w254167 fun m => (L.l χ m).trans ((w453208 _ _ (L.sum χ) (L.ne m none)).symm.trans (by rw [Finset.prod_apply]; rfl))
  have n : ∀ o, v387176 S.𝒰 (fun m => w228282.co M (T m) (o, D.c₀ o) / w228282.co M (T m) (none, D.c₀ none)) ≠ 0 := fun o =>
    w744861 fun m => div_ne_zero (L.ne m o) (L.ne m none)
  rw [w704127.v231836, e, w628129 δ _ _ _ n one_ne_zero, δ.map_one_eq_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun o _ => congrArg (_ * ·) ?_
  have a : ∀ m o, HasDerivAt (fun s => w228282.co M (w754461 (T m) (Δ m) 0 s) (o, D.c₀ o)) _ 0 := fun m o =>
    w399632 (L.mem m) (G.1 m) isSymm_zero (by rw [zero_smul, add_zero]; exact L.w286277.2 (L.ne m o))
  have := w194181 (G.2 (o, D.c₀ o) (none, D.c₀ none) (L.ne · none))
    (.of_forall fun m => (a m o).div (a m none) (by rw [w486723]; exact L.ne m none))
  simp only [w486723] at this
  rw [this, inv_mul_eq_iff_eq_mul₀ (n o), ← map_mul]
  refine congrArg _ (funext fun m => ?_)
  have := L.ne m none
  simp only [Pi.mul_apply, w169090, mul_zero, zero_mul]
  field_simp
end w528174

end w228282.w642562.w231710
