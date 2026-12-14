module
public import P.M63914
public import P.M26297

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w883580
namespace w667124
open w357961 w357961.w080701 w169977

variable (L : w169977)
theorem w301328 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

theorem w741703 (e : ℕ) : NeZero ((L.q₀ : ℕ) ^ e) := ⟨pow_ne_zero _ L.q₀.2.ne_zero⟩

theorem w950697 {m : ℕ} [NeZero m] {Y : w131897 → ZMod m} (h : w369767 Y) : Loc (w136914 Y) :=
  h.1.comp fun z => (z.val : ℤ)

theorem w713388 {Γ : Type} {m : ℕ} {V : w131897 → ℤ} {Z : w131897 → Γ} (h : w704569 V Z) : w704569 (w398963 m V) Z :=
  fun ω ω' e => by simp only [w398963, h ω ω' e]

theorem w319394 {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') {V : w131897 → ℤ} (hV : w369767 (w398963 m V)) :
    w369767 (w398963 m' V) := by
  subst h
  exact hV

theorem w528623 {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') {V : w131897 → ℤ} (hV : w136914 (w398963 m V) = V) :
    w136914 (w398963 m' V) = V := by
  subst h
  exact hV

abbrev w673210 : Type :=
  ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod ((L.q₀ : ℕ) ^ L.b₀) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₁) × (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))

def v269580 (ω : w131897) : (w673210 L) := ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω, fun j : Fin L.N => (L.w007812 j ω, L.w065886 j ω))

abbrev w502714 (k : ℕ) : Type :=
  (a : {i : Fin L.n // (i : ℕ) < k}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀))

abbrev w884313 (k : ℕ) : Type :=
  ((a : {i : Fin L.n // k < (i : ℕ)}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀))) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁)

def low (k : ℕ) (ω : w131897) : (w502714 L) k := fun a => L.X a.1 ω

def high (k : ℕ) (ω : w131897) : (w884313 L) k := (fun a => L.X a.1 ω, L.Z ω, L.R ω)

def proj (k : ℕ) (hk : k < L.n) : (w673210 L) →+ ZMod (L.w990750 k) × (w502714 L) k × (w884313 L) k where
  toFun t := (t.1 ⟨k, hk⟩, fun a => t.1 a.1, (fun a => t.1 a.1, t.2.1, t.2.2.1))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem w797799 (k : ℕ) (hk : k < L.n) : Function.Surjective ((proj L) k hk) := by
  rintro ⟨x, w085608, f1, z, r⟩
  refine ⟨(Function.update (fun i : Fin L.n => if h : (i : ℕ) < k then w085608 ⟨i, h⟩ else
    if h' : k < (i : ℕ) then f1 ⟨i, h'⟩ else 0) ⟨k, hk⟩ x, z, r, 0), ?_⟩
  simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext a
    have w713276 : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    simp [Function.update_of_ne w713276, a.2]
  · funext a
    have w713276 : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    have h2 : ¬ ((a.1 : ℕ) < k) := by have := a.2; omega
    simp [Function.update_of_ne w713276, h2, a.2]

theorem w044136 (k : ℕ) (hk : k < L.n) :
    w369767 (fun ω => (L.X k ω, (low L) k ω, (high L) k ω)) :=
  L.w405995.comp (w904530 ((proj L) k hk) ((w797799 L) k hk))

theorem w790065 {a : ℕ} (ha : a < L.n) : w369767 (L.X a) := by
  let f : (w673210 L) →+ ZMod (L.w990750 a) :=
    { toFun := fun t => t.1 ⟨a, ha⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine L.w405995.comp (w904530 f fun x => ⟨(Function.update (0 : (k : Fin L.n) →
    ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ⟨a, ha⟩ x, 0), ?_⟩)
  simp [f]

theorem w706261 : w369767 L.R := by
  let f : (w673210 L) →+ ZMod ((L.q₀ : ℕ) ^ L.b₁) :=
    { toFun := fun t => t.2.2.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact L.w405995.comp (w904530 f fun x => ⟨(0, 0, x, 0), rfl⟩)

theorem w561247 {c : ℕ} {sc : w816080} {g : w566519} {Lp : ℕ} {t : v298554 g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.w077896 c sc g t G₀ e₀ ε₀) {e : ℕ} (he : e ≤ (L.n + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁)) :
    (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ≤ Real.exp sc.T := by
  have hq : (0 : ℝ) < (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.pos
  have w463900 : 0 ≤ Real.log (L.q₀ : ℕ) := Real.log_nonneg (by exact_mod_cast L.q₀.2.one_lt.le)
  have h1 : (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) = Real.exp (e * Real.log (L.q₀ : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hq]
    push_cast
    rfl
  rw [h1, Real.exp_le_exp]
  have w681963 : (e : ℝ) ≤ ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) := by exact_mod_cast he
  nlinarith [hF.size_le]

theorem w060026 (k : ℕ) :
    Fintype.card ((w502714 L) k) ≤ (L.q₀ : ℕ) ^ ((L.b + 2 * L.b * L.n + L.b₀) * L.n) := by
  rw [Fintype.card_pi, pow_mul]
  simp only [ZMod.card]
  have hq : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  calc ∏ a : {i : Fin L.n // (i : ℕ) < k}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀)
      ≤ ∏ _a : {i : Fin L.n // (i : ℕ) < k}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀) :=
        Finset.prod_le_prod fun a _ => Nat.pow_le_pow_right L.q₀.2.pos (by gcongr; omega)
    _ = ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀)) ^ Fintype.card {i : Fin L.n // (i : ℕ) < k} := by
        simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ L.q₀.2.pos)
        ((Fintype.card_subtype_le _).trans (by simp))

theorem w605858 (k : ℕ) :
    Fintype.card ((w884313 L) k) ≤ (L.q₀ : ℕ) ^ ((L.b + 2 * L.b * L.n + L.b₀) * L.n + L.b₀ + L.b₁) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, pow_add, pow_add, pow_mul]
  simp only [ZMod.card]
  have hq : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  rw [mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  calc ∏ a : {i : Fin L.n // k < (i : ℕ)}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀)
      ≤ ∏ _a : {i : Fin L.n // k < (i : ℕ)}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀) :=
        Finset.prod_le_prod fun a _ => Nat.pow_le_pow_right L.q₀.2.pos (by gcongr; omega)
    _ = ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀)) ^ Fintype.card {i : Fin L.n // k < (i : ℕ)} := by
        simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ L.q₀.2.pos)
        ((Fintype.card_subtype_le _).trans (by simp))

def v498322 (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) : Fin (L.n + 1) :=
  ⟨Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β, by
    rcases β with a | b
    · have := a.2; simp only [Sum.elim_inl]; omega
    · have := b.2; simp only [Sum.elim_inr]; omega⟩

theorem w253789 (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) : (((v498322 L) k hk β : Fin (L.n + 1)) : ℕ) ≠ k := by
  rcases β with a | b
  · have := a.2; simp only [v498322, Sum.elim_inl]; omega
  · simp only [v498322, Sum.elim_inr]; omega

theorem w370239 (k : ℕ) (hk : k < L.n) : Function.Injective ((v498322 L) k hk) := by
  intro β β' h
  have h' := congrArg Fin.val h
  rcases β with a | b <;> rcases β' with a' | b' <;> simp only [v498322, Sum.elim_inl, Sum.elim_inr] at h'
  · exact congrArg Sum.inl (Fin.ext h')
  · have := a.2; omega
  · have := a'.2; omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

theorem w358492 (k : ℕ) (hk : k < L.n) {Q : Fin k ⊕ Fin (L.n - k) → ℕ} [∀ β, NeZero (Q β)]
    (U : ∀ β, w131897 → ZMod (Q β)) (hyb : ℕ → w131897 → ℤ) (hU : ∀ β, w136914 (U β) = hyb (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β))
    (m : ℕ) [NeZero m] (E : w131897 → Fin (L.n + 1) → ZMod m) (hE : w369767 E) {r : ℝ}
    (hpr : v780494 (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ w398963 m (hyb j) ω) ≤ r) :
    ∃ E' : Fin k ⊕ Fin (L.n - k) → w131897 → ZMod m, w369767 (fun ω β => E' β ω) ∧
      ∀ β, v780494 (fun ω => E' β ω ≠ w398963 _ (w136914 (U β)) ω) ≤ r := by
  refine ⟨fun β ω => E ω ((v498322 L) k hk β), ?_, fun β => ?_⟩
  · let f : (Fin (L.n + 1) → ZMod m) →+ (Fin k ⊕ Fin (L.n - k) → ZMod m) :=
      { toFun := fun t => t ∘ (v498322 L) k hk, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact hE.comp (w904530 f ((w370239 L) k hk).surjective_comp_right)
  · refine le_trans (w301328 fun ω h => ⟨(v498322 L) k hk β, (w253789 L) k hk β, ?_⟩) hpr
    rw [hU β] at h
    exact h

def w456020 (k : ℕ) : Fin k ⊕ Fin (L.n - k) → ℕ :=
  Sum.elim (fun a => L.w990750 a) (fun b => L.M (k + 1 + b))

def w038799 (k : ℕ) : (β : Fin k ⊕ Fin (L.n - k)) → w131897 → ZMod ((w456020 L) k β)
  | .inl a => L.X a
  | .inr b => w398963 _ (L.w641148 (k + 1 + b))

theorem w923587 (k : ℕ) (β : Fin k ⊕ Fin (L.n - k)) : NeZero ((w456020 L) k β) := by
  rcases β with a | b
  · exact (w741703 L) _
  · exact (w741703 L) _

theorem w935623 (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) :
    w136914 ((w038799 L) k β) = L.w299127 k (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β) := by
  rcases β with a | b
  · exact (ite_eq_left_of_eq_true _ _ (eq_true a.2)).symm
  · have := b.2
    have e : L.w299127 k (k + 1 + b) = L.w641148 (k + 1 + b) := ite_eq_right_of_eq_false _ _ (eq_false (by omega))
    simp only [w038799, Sum.elim_inr, e]
    exact L.w058114 (by omega)

def w786284 (k : ℕ) : Fin k ⊕ Fin (L.n - k) → ℕ :=
  Sum.elim (fun a => L.w990750 a) (fun b => if k + 1 + b < L.n then L.w990750 (k + 1 + b) else (L.q₀ : ℕ) ^ L.b₁)

def w947571 (c : ℤ) (k : ℕ) : (β : Fin k ⊕ Fin (L.n - k)) → w131897 → ZMod ((w786284 L) k β)
  | .inl a => L.X a
  | .inr b => w398963 _ (L.w143513 c k (k + 1 + b))

theorem w218709 (k : ℕ) (β : Fin k ⊕ Fin (L.n - k)) : NeZero ((w786284 L) k β) := by
  rcases β with a | b
  · exact (w741703 L) _
  · simp only [w786284, Sum.elim_inr]
    split_ifs
    · exact (w741703 L) _
    · exact (w741703 L) _

theorem w528443 : w398963 ((L.q₀ : ℕ) ^ L.b₁) (w136914 L.R) = L.R := by
  funext ω
  simp [w398963, w136914]

theorem w920887 {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) :
    w136914 ((w947571 L) c k β) = L.w143513 c k (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β) := by
  rcases β with a | b
  · exact (ite_eq_left_of_eq_true _ _ (eq_true a.2)).symm
  · have := b.2
    have := (w218709 L) k (.inr b)
    simp only [w947571, Sum.elim_inr]
    by_cases h : k + 1 + b < L.n
    · have e : L.w143513 c k (k + 1 + (b : ℕ)) = L.small (L.w603930 c) (k + 1 + b) := by
        simp only [w143513]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      rw [e]
      exact w528623 (by simp [w786284, h]) (L.w554645 hc h)
    · have e : L.w143513 c k (k + 1 + (b : ℕ)) = w136914 L.R := by
        simp only [w143513]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      rw [e]
      refine w528623 (m := (L.q₀ : ℕ) ^ L.b₁) (by simp [w786284, h]) ?_
      rw [(w528443 L)]


theorem w931669 (c : ℤ) {k j : ℕ} (h1 : k < j) (h2 : j < L.n) :
    L.w143513 c k j = L.small (L.w603930 c) j := by
  simp only [w143513]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem w471260 (c : ℤ) {k : ℕ} (hk : k < L.n) : L.w143513 c k L.n = w136914 L.R := by
  unfold w143513
  simp [show ¬ (L.n < k) by omega]

theorem w754888 {c : ℕ} {sc : w816080} {g : w566519} {Lp : ℕ} {t : v298554 g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.w077896 c sc g t G₀ e₀ ε₀) {e e' : ℕ} (h : e + L.b ≤ e') :
    (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * sc.T ^ c ≤ (((L.q₀ : ℕ) ^ e' : ℕ) : ℝ) := by
  calc (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * sc.T ^ c ≤ (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * (L.u : ℝ) :=
        mul_le_mul_of_nonneg_left hF.w990192 (by positivity)
    _ = (((L.q₀ : ℕ) ^ (e + L.b) : ℕ) : ℝ) := by simp [u, pow_add]
    _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_right L.q₀.2.pos h

theorem w004840 {c : ℕ} {sc : w816080} {g : w566519} {Lp : ℕ} {t : v298554 g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.w077896 c sc g t G₀ e₀ ε₀) {e : ℕ} (h1 : L.b₁ ≤ e) (h2 : e ≤ 2 * L.b * L.n + L.b + L.b₀) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ∧
      (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ≤ Real.exp sc.T := by
  refine ⟨hF.w627466.trans ?_, (w561247 L) hF (by nlinarith)⟩
  push_cast
  exact pow_le_pow_right₀ (by exact_mod_cast L.q₀.2.one_lt.le) h1

theorem w951542 {c : ℕ} {sc : w816080} {g : w566519} {Lp : ℕ} {t : v298554 g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.w077896 c sc g t G₀ e₀ ε₀) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    2 * ((L.n : ℝ) + 1) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / L.B₀ + 2 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) /
      ((L.q₀ : ℕ) : ℝ) ^ L.b₁ + ((L.n : ℝ) + 1) / L.u ≤ sc.τ / 4 := by
  have w094685 : (1 : ℝ) ≤ (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.one_lt.le
  have hqb : (0 : ℝ) < ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  have hB : ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ (L.B₀ : ℝ) := by
    simp only [B₀]
    push_cast
    exact pow_le_pow_right₀ w094685 (by have := L.w903563; omega)
  have hx : 0 ≤ ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  have h := hF.w059889 P hP
  have hu := hF.w432583
  rw [mul_div_assoc] at h hu
  have hn : (0 : ℝ) ≤ L.n := by positivity
  have h1 : 2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / L.B₀ ≤
      2 * ((L.n : ℝ) + 1) * (((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hqb hB
  simp only [Nat.cast_pow] at h1 hu ⊢
  rw [mul_div_assoc 2 (((P : ℕ) : ℝ) ^ sc.n)]
  nlinarith [mul_nonneg hn hx]

end w667124
end w883580
