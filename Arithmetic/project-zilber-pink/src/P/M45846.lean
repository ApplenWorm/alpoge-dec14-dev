module
public import P.M91076
public import P.M94726
public import P.M11071
public import P.M12075

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : w131897 → ZMod (p ^ n)}

def w550634 (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0
  | 0 => a 0
  | m + 1 => fun μ => min (a (m + 1) μ) ((a (m + 1) μ + c m μ) / 2)

def w694829 (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ => max (c m μ) ((a (m + 1) μ + c m μ) / 2)

def w463164 (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (a (m + 1) - c m)) (w883580.v036057 p (a (m + 1) - c m))

private theorem w125816 (ha : w849085 (n + 1) a) (hc : w849085 n c) : w849085 (n + 1) (w550634 a c) := by
  obtain ⟨w845128, ⟨A, hA⟩, w141433, w276667⟩ := ha
  obtain ⟨w871141, -, ac, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · cases m with
    | zero => exact w845128 0
    | succ m => exact (w845128 (m + 1)).min (((w845128 (m + 1)).add (w871141 m)).div_const 2)
  · cases m with
    | zero => exact hA 0 μ
    | succ m => exact (min_le_left _ _).trans (hA (m + 1) μ)
  · cases m with
    | zero => exact (min_le_left _ _).trans (w141433 0 μ)
    | succ m =>
      exact min_le_min (w141433 (m + 1) μ) (by gcongr; exacts [w141433 (m + 1) μ, ac m μ])
  · cases m with
    | zero => omega
    | succ m =>
      funext μ
      simp [w550634, w276667 (m + 1) hm]

private theorem w066757 (ha : w849085 (n + 1) a) (hc : w849085 n c) : w849085 (n + 1) (w694829 a c) := by
  obtain ⟨w845128, ⟨A, hA⟩, w141433, w276667⟩ := ha
  obtain ⟨w871141, ⟨C, hC⟩, ac, zc⟩ := hc
  refine ⟨fun m => (w871141 m).max (((w845128 (m + 1)).add (w871141 m)).div_const 2), ⟨A + C, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine max_le ((hC m μ).trans le_add_self) ?_
    calc (a (m + 1) μ + c m μ) / 2 ≤ a (m + 1) μ + c m μ := half_le_self (by positivity)
      _ ≤ A + C := add_le_add (hA _ μ) (hC m μ)
  · exact max_le_max (ac m μ) (by gcongr; exacts [w141433 (m + 1) μ, ac m μ])
  · funext μ
    simp [w694829, zc m (by omega), w276667 (m + 1) (by omega)]

private theorem w889887 (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : w550634 a c (m + 1) μ ≤ w694829 a c m μ :=
  (min_le_right _ _).trans (le_max_right _ _)

variable {E₁ E₂ : w131897 → ZMod (p ^ (n + 1))}

private theorem w794928 (ha : w849085 (n + 1) a) (hc : w849085 n c) :
    w521941 p (n + 1) a (w550634 a c) + w521941 p (n + 1) c (w694829 a c) = w463164 p n a c / 2 := by
  have key : ∀ m, w629832 p (w883580.v036057 p (a (m + 1))) (w883580.v036057 p (w550634 a c (m + 1))) =
      w025060 p (w883580.v036057 p (a (m + 1) - c m)) (w883580.v036057 p (a (m + 1) - c m)) / 4 ∧
      w629832 p (w883580.v036057 p (c m)) (w883580.v036057 p (w694829 a c m)) =
      w025060 p (w883580.v036057 p (a (m + 1) - c m)) (w883580.v036057 p (a (m + 1) - c m)) / 4 := by
    intro m
    constructor
    · simp only [w629832, w025060]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ v383305 p
      · simp only [w883580.v036057, Set.indicator_of_mem h, Pi.sub_apply, w550634]
        rw [w329844.w173743]
        ring
      · simp [w883580.v036057, h]
    · simp only [w629832, w025060]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ v383305 p
      · simp only [w883580.v036057, Set.indicator_of_mem h, Pi.sub_apply, w694829]
        rw [w329844.w545253]
        ring
      · simp [w883580.v036057, h]
  have h0 : w629832 p (w883580.v036057 p (a 0)) (w883580.v036057 p (w550634 a c 0)) = 0 := by
    simp [w550634, w629832]
  have hn : w629832 p (w883580.v036057 p (c n)) (w883580.v036057 p (w694829 a c n)) = 0 := by
    have h1 : c n = 0 := hc.2.2.2 n le_rfl
    have h2 : a (n + 1) = 0 := ha.2.2.2 (n + 1) le_rfl
    have h3 : w694829 a c n = 0 := by
      funext μ
      simp [w694829, h1, h2]
    simp [w629832, h1, h3, w883580.v036057]
  unfold w521941 w463164
  rw [Finset.sum_range_succ', Finset.sum_range_succ, h0, hn, add_zero, add_zero, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(key m).1, (key m).2]
  ring

private theorem w484600 (ha : w849085 (n + 1) a) (hc : w849085 n c) (hE : w369767 (v908891 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    w255659 S (n + 1) (w550634 a c) (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂
        w255659 S (n + 1) (w694829 a c) E₂ =
      w255659 S (n + 1) (w550634 a c) E₁ ⊞₂ w255659 S (n + 1) (w694829 a c) E₂ := by
  have h := w356145 S (w125816 ha hc) (w066757 ha hc) 1
    (fun m μ _ => by simpa using w889887 a c m μ) β (κ : ZMod (p ^ (n + 1))) hE
  simpa using h

private theorem w874421 (ha : w849085 (n + 1) a) (hc : w849085 n c) (hE : w369767 (v908891 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    dist (w255659 S (n + 1) a E₁ ⊞₂ w255659 S (n + 1) c E₂)
        (w255659 S (n + 1) (w550634 a c) E₁ ⊞₂ w255659 S (n + 1) (w694829 a c) E₂) ^ 2 = w463164 p n a c / 2 ∧
      dist (w255659 S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ w255659 S (n + 1) c E₂)
        (w255659 S (n + 1) (w550634 a c) E₁ ⊞₂ w255659 S (n + 1) (w694829 a c) E₂) ^ 2 = w463164 p n a c / 2 := by
  have hc1 := w329844.w650086 hc (Nat.le_succ n)
  have hA := w125816 ha hc
  have hC := w066757 ha hc
  constructor
  · rw [w329844.w904140 S ha hA hc1 hC hE, w794928 ha hc]
  · rw [← w484600 S ha hc hE β κ,
      w329844.w904140 S ha hA hc1 hC (w695525.w440379 hE β _), w794928 ha hc]

private theorem w176123 (ha : w849085 (n + 1) a) (hc : w849085 n c) (hE : w369767 (v908891 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * w463164 p n a c ≤
      dist (w255659 S (n + 1) a E₁ ⊞₂ w255659 S (n + 1) c E₂)
        (w255659 S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ w255659 S (n + 1) c E₂) ^ 2 := by
  unfold w463164
  exact w883580.w207951.w685478 S ha hc hE β κ

theorem w372014 (ha : w849085 (n + 1) a) (hc : w849085 n c) (hE : w369767 (v908891 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    mid (w255659 S (n + 1) a E₁ ⊞₂ w255659 S (n + 1) c E₂)
        (w255659 S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ w255659 S (n + 1) c E₂) =
      w255659 S (n + 1) (w550634 a c) E₁ ⊞₂ w255659 S (n + 1) (w694829 a c) E₂ := by
  have h := w874421 S ha hc hE β κ
  exact w329844.w038376 h.1 h.2 (w176123 S ha hc hE β κ)

private def w050647 (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : ZMod (p ^ (n + 1)) :=
  ((f.val + p ^ n * t.val : ℕ) : ZMod (p ^ (n + 1)))

private theorem w024983 (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : f.val + p ^ n * t.val < p ^ (n + 1) := by
  have hf : f.val < p ^ n := ZMod.val_lt f
  have ht : t.val < p := ZMod.val_lt t
  calc f.val + p ^ n * t.val < p ^ n + p ^ n * t.val := by omega
    _ = p ^ n * (t.val + 1) := by ring
    _ ≤ p ^ n * p := Nat.mul_le_mul_left _ ht
    _ = p ^ (n + 1) := (pow_succ p n).symm

private theorem w385325 (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) :
    (w050647 n f t).val = f.val + p ^ n * t.val :=
  ZMod.val_cast_of_lt (w024983 n f t)

private theorem w507931 (n : ℕ) {f f' : ZMod (p ^ n)} {t t' : ZMod p} (h : w050647 n f t = w050647 n f' t') :
    f = f' ∧ t = t' := by
  have w573381 := congrArg ZMod.val h
  rw [w385325, w385325] at w573381
  have hf : f.val < p ^ n := ZMod.val_lt f
  have hf' : f'.val < p ^ n := ZMod.val_lt f'
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have h1 : f.val = f'.val := by
    have := congrArg (· % p ^ n) w573381
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hf'] at this
    exact this
  have h2 : t.val = t'.val := by
    have := congrArg (· / p ^ n) w573381
    simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hf, Nat.div_eq_of_lt hf', zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem w524105 (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : v040221 p n (w050647 n f t) = f := by
  unfold v040221
  rw [w385325, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

private def w501520 (n : ℕ) (x : (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ZMod p)) :
    ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) :=
  (w050647 n x.1.1 x.2.1, w050647 n x.1.2 x.2.2)

private theorem w299920 (n : ℕ) : Function.Bijective (w501520 (p := p) n) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
  · obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := x
    obtain ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩ := y
    simp only [w501520, Prod.mk.injEq] at h
    obtain ⟨e₁, e₂⟩ := w507931 n h.1
    obtain ⟨e₃, e₄⟩ := w507931 n h.2
    subst e₁ e₂ e₃ e₄
    rfl
  · simp only [Fintype.card_prod, ZMod.card]
    ring

private theorem v768555 {F₁ F₂ : w131897 → ZMod (p ^ n)} (hF : w369767 (v908891 F₁ F₂)) :
    ∃ E₁ E₂ : w131897 → ZMod (p ^ (n + 1)), w369767 (v908891 E₁ E₂) ∧ v040221 p n ∘ E₁ = F₁ ∧ v040221 p n ∘ E₂ = F₂ := by
  obtain ⟨T, hT, hi⟩ := w264918 (ZMod p × ZMod p) hF.1
  have hX : w369767 (v908891 (v908891 F₁ F₂) T) := w250976.2 ⟨hF, hT, hi.symm⟩
  have hU := w063112.w523873 hX (Equiv.ofBijective _ (w299920 (p := p) n))
  refine ⟨fun ω => w050647 n (F₁ ω) (T ω).1, fun ω => w050647 n (F₂ ω) (T ω).2, hU, ?_, ?_⟩
  · funext ω
    exact w524105 n _ _
  · funext ω
    exact w524105 n _ _

private theorem w050805 (ha : w849085 n a) (hc : w849085 n c) : w849085 n (w550634 a c) := by
  obtain ⟨w845128, ⟨A, hA⟩, w141433, w276667⟩ := ha
  obtain ⟨w871141, -, ac, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · cases m with
    | zero => exact w845128 0
    | succ m => exact (w845128 (m + 1)).min (((w845128 (m + 1)).add (w871141 m)).div_const 2)
  · cases m with
    | zero => exact hA 0 μ
    | succ m => exact (min_le_left _ _).trans (hA (m + 1) μ)
  · cases m with
    | zero => exact (min_le_left _ _).trans (w141433 0 μ)
    | succ m =>
      exact min_le_min (w141433 (m + 1) μ) (by gcongr; exacts [w141433 (m + 1) μ, ac m μ])
  · cases m with
    | zero => exact w276667 0 hm
    | succ m =>
      funext μ
      simp [w550634, w276667 (m + 1) hm]

private theorem w400803 (ha : w849085 n a) (hc : w849085 n c) : w849085 n (w694829 a c) := by
  obtain ⟨w845128, ⟨A, hA⟩, w141433, w276667⟩ := ha
  obtain ⟨w871141, ⟨C, hC⟩, ac, zc⟩ := hc
  refine ⟨fun m => (w871141 m).max (((w845128 (m + 1)).add (w871141 m)).div_const 2), ⟨A + C, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine max_le ((hC m μ).trans le_add_self) ?_
    calc (a (m + 1) μ + c m μ) / 2 ≤ a (m + 1) μ + c m μ := half_le_self (by positivity)
      _ ≤ A + C := add_le_add (hA _ μ) (hC m μ)
  · exact max_le_max (ac m μ) (by gcongr; exacts [w141433 (m + 1) μ, ac m μ])
  · funext μ
    simp [w694829, zc m hm, w276667 (m + 1) (by omega)]

private theorem w512859 {x : ℕ → ℝ → ℝ≥0} (hx : w849085 n x) {L : w131897 → ZMod (p ^ (n + 1))} (hL : w369767 L)
    {F : w131897 → ZMod (p ^ n)} (hF : v040221 p n ∘ L = F) : w255659 S (n + 1) x L = w255659 S n x F := by
  rw [(w761562 S hx (Nat.le_succ n) hL).2, hF]

theorem w046093 {F₁ F₂ : w131897 → ZMod (p ^ n)} (ha : w849085 n a) (hc : w849085 n c) (hF : w369767 (v908891 F₁ F₂))
    (β κ : (ZMod (p ^ n))ˣ) :
    mid (w255659 S n a F₁ ⊞₂ w255659 S n c F₂)
        (w255659 S n a (fun ω => β * F₁ ω + (p : ZMod (p ^ n)) * κ * F₂ ω) ⊞₂ w255659 S n c F₂) =
      w255659 S n (w550634 a c) F₁ ⊞₂ w255659 S n (w694829 a c) F₂ := by
  obtain ⟨E₁, E₂, hE, h₁, h₂⟩ := v768555 hF
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  obtain ⟨β', hβ⟩ := ZMod.unitsMap_surjective hd β
  obtain ⟨κ', hκ⟩ := ZMod.unitsMap_surjective hd κ
  have hr : ∀ y : ZMod (p ^ (n + 1)), v040221 p n y = ZMod.castHom hd (ZMod (p ^ n)) y :=
    fun y => w659106 (Nat.le_succ n) y
  have hβ' : v040221 p n (β' : ZMod (p ^ (n + 1))) = β := by
    rw [hr, ← hβ, ZMod.unitsMap_val]; rfl
  have hκ' : v040221 p n (κ' : ZMod (p ^ (n + 1))) = κ := by
    rw [hr, ← hκ, ZMod.unitsMap_val]; rfl
  have hp' : v040221 p n ((p : ℕ) : ZMod (p ^ (n + 1))) = ((p : ℕ) : ZMod (p ^ n)) := by
    rw [hr, map_natCast]
  have w800729 : v040221 p n ∘ (fun ω => (β' : ZMod (p ^ (n + 1))) * E₁ ω + (p : ZMod (p ^ (n + 1))) * (κ' : ZMod (p ^ (n + 1))) * E₂ ω) =
      fun ω => (β : ZMod (p ^ n)) * F₁ ω + (p : ZMod (p ^ n)) * (κ : ZMod (p ^ n)) * F₂ ω := by
    funext ω
    have e₁ : v040221 p n (E₁ ω) = F₁ ω := congrFun h₁ ω
    have e₂ : v040221 p n (E₂ ω) = F₂ ω := congrFun h₂ ω
    simp only [Function.comp_apply]
    rw [w315292 (Nat.le_succ n), w574632 (Nat.le_succ n), w574632 (Nat.le_succ n), w574632 (Nat.le_succ n),
      hβ', hκ', hp', e₁, e₂]
  have hA := w050805 ha hc
  have hC := w400803 ha hc
  have hs := (w695525.w440379 hE β' ((p : ZMod (p ^ (n + 1))) * (κ' : ZMod (p ^ (n + 1))))).v206528
  have h := w372014 S (w329844.w650086 ha (Nat.le_succ n)) hc hE β' κ'
  rw [w512859 S ha hE.v206528 h₁, w512859 S hc hE.snd h₂, w512859 S hA hE.v206528 h₁,
    w512859 S hC hE.snd h₂] at h
  rw [w512859 S ha (by simpa only [mul_assoc] using hs) w800729] at h
  exact h

end w883580.Cone
