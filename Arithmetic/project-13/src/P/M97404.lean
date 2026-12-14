import P.M60356

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044)

variable {p : ℕ} [Fact p.Prime]

private theorem w882793 {A σ : Type} [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A (v608917 p)) (f : σ → A)
    (α₀ : σ) (hd : ∀ α, (w α (f α)).coeff 0 ≠ 0)
    (ho : ∀ α, α ≠ α₀ → ∀ β, β ≠ α → (w α (f β)).coeff 0 = 0) : w012146 w := by
  unfold w012146
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ β, ∑ α, g α * (w α (f β)).coeff 0 = 0 := fun β => by
    simpa [Finset.sum_apply] using congrFun hg (f β)
  have h0 : g α₀ = 0 := by
    have := ev α₀
    rw [Finset.sum_eq_single α₀ (fun α _ hα => by rw [ho α hα α₀ (Ne.symm hα), mul_zero])
        (by simp)] at this
    exact (mul_eq_zero.1 this).resolve_right (hd α₀)
  intro β
  by_cases hβ : β = α₀
  · exact hβ ▸ h0
  have := ev β
  rw [Finset.sum_eq_single β (fun α _ hα => by
      by_cases h : α = α₀
      · rw [h, h0, zero_mul]
      · rw [ho α h β (Ne.symm hα), mul_zero]) (by simp)] at this
  exact (mul_eq_zero.1 this).resolve_right (hd β)

private theorem w468377 {A : Type} (v : A → v608917 p) (a : A) (ha : (v a).coeff 0 ≠ 0) :
    w012146 (Matrix.of fun (_ : Unit) => v) :=
  w882793 _ (fun _ => a) () (fun _ => ha) (fun _ h => absurd rfl h)

private theorem w640085 (x : v608917 p) (h : x.coeff 0 = 0) : (p : v608917 p) ∣ x := by
  by_cases hx : x = 0
  · exact hx ▸ dvd_zero _
  obtain ⟨k, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
  cases k with
  | zero => simp at h; exact absurd h hb
  | succ k => exact ⟨(p : v608917 p) ^ k * b, by ring⟩

private theorem w480219 (n : ℕ) (x : v608917 p) : ∃ t : ℕ → w702044 p,
    (p : v608917 p) ^ n ∣ x - ∑ c ∈ Finset.range n,
        (p : v608917 p) ^ c * WittVector.teichmuller p (t c) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, y, hy⟩ := ih
    obtain ⟨z, hz⟩ := w640085 (y - WittVector.teichmuller p (y.coeff 0)) (by
      have := (WittVector.constantCoeff (p := p) (R := w702044 p)).map_sub y
          (WittVector.teichmuller p (y.coeff 0))
      simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
          sub_self] at this
      exact this)
    refine ⟨fun c => if c < n then t c else y.coeff 0, z, ?_⟩
    have e : ∑ c ∈ Finset.range n, (p : v608917 p) ^ c * WittVector.teichmuller p
        (if c < n then t c else y.coeff 0) =
        ∑ c ∈ Finset.range n, (p : v608917 p) ^ c * WittVector.teichmuller p (t c) :=
      Finset.sum_congr rfl fun c hc => by rw [ite_eq_left (Finset.mem_range.1 hc)]
    simp only [Finset.sum_range_succ, e, lt_irrefl, ite_false]
    calc x - (∑ c ∈ Finset.range n, (p : v608917 p) ^ c * WittVector.teichmuller p (t c) +
          (p : v608917 p) ^ n * WittVector.teichmuller p (y.coeff 0))
        = (p : v608917 p) ^ n * (y - WittVector.teichmuller p (y.coeff 0)) := by
          rw [← sub_sub, hy]; ring
      _ = (p : v608917 p) ^ (n + 1) * z := by rw [hz]; ring

section w775258
variable {A J : Type} [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ}

private def w209872 (a : A) (k : J → A) (s : J → v608917 p) (l : A) : v608917 p :=
  (if l = a then 1 else 0) + ∑ j, if k j = l then s j else 0

private def w846462 (k : J → A) (s : J → v608917 p) (b : Fin N × J) : A ⊕ (Fin N × J) → v608917 p :=
  Sum.elim (fun l => if k b.2 = l then s b.2 else 0) fun b' => if b' = b then 1 else 0

private def w659863 (a : A) (k : J → A) (s : J → v608917 p) :
    Matrix (Option (Fin N × J)) (A ⊕ (Fin N × J)) (v608917 p) :=
  Matrix.of fun α => α.elim (Sum.elim (w209872 a k s) 0) (w846462 k s)

private def w928623 (a : A) (k : J → A) (s : J → v608917 p) (i : Fin N) (t : Finset J) :
    Matrix (Option J) (A ⊕ (Fin N × J)) (v608917 p) :=
  Matrix.of fun α => α.elim (Sum.elim (w209872 a k s) 0 - ∑ j ∈ t, w846462 k s (i, j)) fun j =>
      w846462 k s (i, j)

private def w998301 (a : A) (i : Fin N) : A ⊕ (Fin N × J) → ℤ :=
  Sum.elim (fun l => if l = a then 1 else 0) fun b => if b.1 = i then -1 else 0

variable {a : A} {k : J → A} {s : J → v608917 p}

omit [Fintype J] in
private theorem w110224 (hka : ∀ j, k j = a → s j = 0) (b : Fin N × J) :
    (w846462 k s b (.inl a)).coeff 0 = 0 := by
  by_cases h : k b.2 = a
  · simp [w846462, h, hka _ h]
  · simp [w846462, h]

omit [DecidableEq J] in
private theorem w456455 (hka : ∀ j, k j = a → s j = 0) : w209872 a k s a = 1 := by
  simp only [w209872, ite_true]
  rw [Finset.sum_eq_zero fun j _ => by by_cases h : k j = a <;> simp [h, hka], add_zero]

private theorem w067274 (hka : ∀ j, k j = a → s j = 0) :
    w012146 (w659863 (N := N) a k s) := by
  refine w882793 _ (fun α => α.elim (.inl a) .inr) none
      (fun α => ?_) fun α hα β hβ => ?_
  · cases α with
    | none => simp [w659863, w456455 hka]
    | some b => simp [w659863, w846462]
  · cases α with
    | none => exact absurd rfl hα
    | some b =>
      cases β with
      | none => simpa [w659863] using w110224 hka b
      | some b' =>
        have hb : b' ≠ b := fun h => hβ (congrArg some h)
        simp [w659863, w846462, hb]

private theorem w294645 (hka : ∀ j, k j = a → s j = 0) (i : Fin N) (t : Finset J) :
    w012146 (w928623 a k s i t) := by
  refine w882793 _ (fun α => α.elim (.inl a) fun j => .inr (i, j)) none (fun α => ?_)
    fun α hα β hβ => ?_
  · cases α with
    | none =>
      have : ∑ j ∈ t, w846462 k s (i, j) (.inl a) = 0 := Finset.sum_eq_zero fun j _ => by
        by_cases h : k j = a
        · simp [w846462, h, hka _ h]
        · simp [w846462, h]
      simp [w928623, w456455 hka, Finset.sum_apply, this]
    | some j => simp [w928623, w846462]
  · cases α with
    | none => exact absurd rfl hα
    | some j =>
      cases β with
      | none => simpa [w928623] using w110224 hka (i, j)
      | some j' =>
        have hj : j' ≠ j := fun h => hβ (congrArg some h)
        simp [w928623, w846462, hj]

private theorem w939794 (i : Fin N) {t : Finset J} {j : J} (hj : j ∉ t) :
    (w928623 a k s i t).updateRow none
        (w928623 a k s i t none + ((p : v608917 p) ^ 0 * -1) • w928623 a k s i t (some j)) =
      w928623 a k s i (insert j t) := by
  refine Matrix.ext fun α β => ?_
  cases α with
  | none =>
    simp only [Matrix.updateRow_self, w928623, Matrix.of_apply, Option.elim, Finset.sum_insert hj,
        Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, pow_zero, one_mul, smul_eq_mul]
    ring
  | some j' => simp [w928623, Matrix.updateRow_ne]

private theorem w779180 (i : Fin N) :
    w928623 a k s i Finset.univ none = fun β => ((w998301 (J := J) a i β : ℤ) : v608917 p) := by
  funext β
  cases β with
  | inl l =>
    simp only [w928623, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inl,
        Finset.sum_apply, w846462,
      w209872, w998301]
    split_ifs <;> simp
  | inr b =>
    simp only [w928623, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inr,
        Finset.sum_apply, w846462,
      w998301, Pi.zero_apply, zero_sub]
    by_cases h : b.1 = i
    · rw [ite_eq_left h, Finset.sum_eq_single b.2
          (fun j _ hj => ite_eq_right fun e => hj (by rw [e])) (by simp)]
      simp [Prod.ext_iff, h]
    · rw [ite_eq_right h, Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h (by rw [e])]
      simp
end w775258

section Rule
variable [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n} {ρ : w672285 W n} {κ : ℝ}

private def w640961 {σ : Type} (j₀ : Fin n) (e : σ → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j₀ then e q.1 else 0

private theorem w184451 {σ ι : Type} (j₀ : Fin n) (e : ι → σ → ℝ≥0) (t : Finset ι) :
    w640961 j₀ (∑ i ∈ t, e i) = ∑ i ∈ t, w640961 j₀ (e i) := by
  funext q
  simp only [w640961, Finset.sum_apply]
  split_ifs <;> simp

private theorem w477531 {σ : Type} (j₀ : Fin n) (c : ℝ≥0) (e : σ → ℝ≥0) :
    w640961 j₀ (c • e) = c • w640961 j₀ e := by
  funext q
  simp only [w640961, Pi.smul_apply]
  split_ifs <;> simp

private theorem w258280 {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n) :
    w640961 j₀ (fun _ : σ => (1 : ℝ≥0)) = ∑ α, w640961 j₀ (Pi.single α 1) := by
  rw [← w184451]
  congr 1
  funext β
  simp [Finset.sum_apply, Pi.single_apply]

private theorem w048760 {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n)
    (e e' : σ → ℝ≥0) :
    ∑ x, ∑ y, (w640961 j₀ e x : ℝ) * w075803.v376252 σ n κ x y * (w640961 j₀ e' y : ℝ) =
      ((j₀ : ℕ) + 1) * κ * ∑ α, (e α : ℝ) * e' α := by
  simp only [w640961, w075803.v376252, Fintype.sum_prod_type]
  simp [apply_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

private theorem w713428 (hρ : w970193 ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    (E : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (hE : w369767 fun ω α => E α ω)
    (hw : w012146 w) :
    ρ E w 0 = 0 := by
  simpa [w903466.zero_smul'] using hρ.smul E w 0 0 hE hw

omit [NeZero p] in
private theorem w817266 {X X' ι : Type} (Φ : (X → ℝ≥0) → W.M.F) (Φ' : (X' → ℝ≥0) → W.M.F)
    (add : ∀ a b, Φ (a + b) = Φ a ⊞₂ Φ b) (add' : ∀ a b, Φ' (a + b) = Φ' a ⊞₂ Φ' b)
    (zero : Φ 0 = Φ' 0)
    (c : ι → X → ℝ≥0) (c' : ι → X' → ℝ≥0) (hc : ∀ i, Φ (c i) = Φ' (c' i)) (t : Finset ι) :
    Φ (∑ i ∈ t, c i) = Φ' (∑ i ∈ t, c' i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add, add', hc, ih]

private theorem w401337 (hρ : w970193 ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ] [DecidableEq σ]
    (E : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (hE : w369767 fun ω α => E α ω)
    (hw : w012146 w) (α : σ)
    (j₀ : Fin n) :
    ρ E w (w640961 j₀ (Pi.single α 1)) =
        ρ E (Matrix.of fun _ : Unit => w α) (Pi.single ((), j₀) 1) := by
  let i : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have hi : ∀ u, i u = α := fun _ => rfl
  rw [hρ.sub E w i _ hE hw fun q hq => ?_]
  · congr 1
    funext q
    simp [w640961, Pi.single_apply, Prod.ext_iff, hi]
  · have : q.1 ≠ α := fun h => hq ⟨(), h.symm⟩
    simp [w640961, this]

private theorem w136991 (hρ : w970193 ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    [DecidableEq σ] (E : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p))
        (hE : w369767 fun ω α => E α ω)
    (hw : w012146 w) (j₀ : Fin n) (e e' : σ → ℝ≥0) :
    dist (ρ E w (w640961 j₀ e)) (ρ E w (w640961 j₀ e')) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * ∑ α, ((e α : ℝ) - e' α) ^ 2 := by
  rw [w222326, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw,
      w048760,
    w048760, w048760]
  have e : ∑ α, ((e α : ℝ) - e' α) ^ 2 = ∑ α, (e α : ℝ) * e α + ∑ α, (e' α : ℝ) * e' α -
      2 * ∑ α, (e α : ℝ) * e' α := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

private theorem w093103 (hρ : w970193 ζ ρ κ) {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B]
    [DecidableEq B] (Z : A → w131897 → ZMod (p ^ n)) (E : A ⊕ B → w131897 → ZMod (p ^ n))
        (w478534 : ∀ l, E (.inl l) = Z l)
    (w512847 : w369767 fun ω α => Z α ω) (hE : w369767 fun ω α => E α ω) (v : A → v608917 p)
    (w573381 : w012146 (Matrix.of fun _ : Unit => v)) (q : Unit × Fin n → ℝ≥0) :
    ρ Z (Matrix.of fun _ : Unit => v) q = ρ E (Matrix.of fun _ : Unit => Sum.elim v 0) q := by
  let L : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = .inl α then 1 else 0
  have w002935 : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * E β ω = Z α ω := fun α ω => by
    simp [L, w478534]
  have hZ' : w369767 fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * E β ω := by simpa only [w002935] using w512847
  have h := hρ.pull E L (Matrix.of fun _ : Unit => v) q hE hZ' w573381
  simp only [w002935] at h
  rw [h]
  congr 1
  funext u β
  cases β with
  | inl l => simp [L, Matrix.mul_apply]
  | inr b => simp [L, Matrix.mul_apply]

private theorem w289994 (hρ : w970193 ζ ρ κ) {A : Type} [Fintype A] [DecidableEq A]
    (E : A → w131897 → ZMod (p ^ n)) (hE : w369767 fun ω α => E α ω) (L : A → ℤ) (a : A) (ha : L a = 1)
    (q : Unit × Fin n → ℝ≥0) :
    (w369767 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω) ∧
      ρ E (Matrix.of fun _ : Unit => fun β => ((L β : ℤ) : v608917 p)) q =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * E β ω) q := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    AddMonoidHom.mk' (fun v _ => ∑ β, (L β : ZMod (p ^ n)) * v β) fun v v' => by
      funext _
      simp [mul_add, Finset.sum_add_distrib]
  have hu : w369767 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω :=
    hE.comp (w080701.w904530 f fun c => ⟨Pi.single a (c ()), funext fun _ => by
      simp [f, Pi.single_apply, ha]⟩)
  refine ⟨hu, ?_⟩
  have one : w012146 (1 : Matrix Unit Unit (v608917 p)) :=
    w882793 _ id () (fun _ => by simp) fun _ h => absurd rfl h
  have h := hρ.pull E (Matrix.of fun (_ : Unit) β => L β)
      (1 : Matrix Unit Unit (v608917 p)) q hE hu one
  simp only [Matrix.one_mul, Matrix.of_apply] at h
  rw [← hρ.base _ q hu, h]
  rfl
end Rule

section w693077
variable [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n} {ρ : w672285 W n} {κ : ℝ}
  {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ} {a : A} {k : J → A}
  {s : J → v608917 p}

private def w602653 (i : Fin N) : Option (Fin N × J) → ℝ≥0 :=
  fun α => α.elim 1 fun b => if b.1 = i then 1 else 0

private def w824943 (N : ℕ) : Option (Fin N × J) → ℝ≥0 := fun α => α.elim 1 fun _ => (N : ℝ≥0)⁻¹

private theorem w740320 (hρ : w970193 ζ ρ κ) (E : A ⊕ (Fin N × J) → w131897 → ZMod (p ^ n))
    (hE : w369767 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N)
    (t : Finset J) :
    ρ E (w928623 a k s i t) (w640961 j₀ fun _ => 1) =
        ρ E (w928623 a k s i ∅) (w640961 j₀ fun _ => 1) := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    rw [← ih, ← w939794 i hj]
    exact hρ.w381272 E _ _ none (some j) 0 (-1) (by simp) hE
        (w294645 hka i t) fun _ => le_rfl

private theorem w193268 (hρ : w970193 ζ ρ κ) (E : A ⊕ (Fin N × J) → w131897 → ZMod (p ^ n))
    (hE : w369767 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N) :
    ρ E (w659863 a k s) (w640961 j₀ (w602653 i)) =
      ρ E (w928623 a k s i Finset.univ) (w640961 j₀ fun _ => 1) := by
  rw [w740320 hρ E hE hka j₀ i]
  let e : Option J ↪ Option (Fin N × J) :=
    ⟨Option.map fun j => (i, j), Option.map_injective fun _ _ h => (Prod.ext_iff.1 h).2⟩
  have he : ∀ α, e α = Option.map (fun j => (i, j)) α := fun _ => rfl
  rw [hρ.sub E _ e _ hE (w067274 hka) fun q hq => ?_]
  · congr 1
    · funext α β
      cases α <;> simp [he, w659863, w928623]
    · funext q
      rcases q with ⟨α, j⟩
      cases α <;> simp [he, w640961, w602653]
  · rcases q with ⟨α, j⟩
    cases α with
    | none => exact absurd ⟨none, rfl⟩ hq
    | some b =>
      have : b.1 ≠ i := fun h => hq ⟨some b.2, by simp [he, ← h]⟩
      simp [w640961, w602653, this]

private theorem w064075 (hρ : w970193 ζ ρ κ) (E : A ⊕ (Fin (N + 1) × J) → w131897 → ZMod (p ^ n))
    (hE : w369767 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    ρ E (w659863 a k s) (w640961 j₀ (w824943 (N + 1))) =
      ((N : ℝ≥0) + 1)⁻¹ • ρ E (w659863 a k s) (∑ i, w640961 j₀ (w602653 i)) := by
  rw [← hρ.smul _ _ _ _ hE (w067274 hka), ← w184451, ← w477531]
  congr 2
  funext α
  cases α with
  | none =>
    simp only [w824943, w602653, Option.elim, Pi.smul_apply, Finset.sum_apply,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [inv_mul_cancel₀ (by positivity)]
  | some b =>
    simp [w824943, w602653, Finset.sum_apply]

private theorem w510656 (hρ : w970193 ζ ρ κ) (Z : A → w131897 → ZMod (p ^ n))
    (E : A ⊕ (Fin (N + 1) × J) → w131897 → ZMod (p ^ n)) (w478534 : ∀ l, E (.inl l) = Z l)
    (w512847 : w369767 fun ω α => Z α ω)
    (hE : w369767 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    dist (ρ Z (Matrix.of fun _ : Unit => w209872 a k s) (Pi.single ((), j₀) 1))
        (ρ E (w659863 a k s) (w640961 j₀ (w824943 (N + 1)))) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * (Fintype.card J / (N + 1)) := by
  have w573381 : w012146 (Matrix.of fun _ : Unit => w209872 a k s) :=
      w468377 _ a (by simp [w456455 hka])
  rw [w093103 hρ Z E w478534 w512847 hE _ w573381,
    show (Matrix.of fun _ : Unit => Sum.elim (w209872 a k s) (0 : Fin (N + 1) × J → v608917 p)) =
      Matrix.of fun _ : Unit => w659863 a k s none from rfl,
    ← w401337 hρ E _ hE (w067274 hka) none j₀,
        w136991 hρ E _ hE (w067274 hka)]
  congr 1
  rw [Fintype.sum_option]
  simp [w824943]
  field_simp
end w693077

theorem w431870 : w760748 := by
  intro p _ _ W _ D S U lam m hU hI ok w681908 o ho ξ w005195 hξ w474137 A _ _ Z w w512847 hw _
  have hZ' : w369767 fun ω α => w080701.v040221 p (o + 1) (Z α ω) := w095198 w512847 fun _ => by omega
  obtain ⟨a, ha⟩ : ∃ a, (w () a).coeff 0 ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact (show LinearIndependent _ _ from hw).ne_zero () (funext h)
  obtain ⟨u, hu⟩ := WittVector.isUnit_of_coeff_zero_ne_zero _ ha
  let w₀ : A → v608917 p := fun l => ((u⁻¹ : (v608917 p)ˣ) : v608917 p) * w () l
  have hw₀ : w₀ a = 1 := by simp [w₀, ← hu]
  have w571930 : w012146 (Matrix.of fun (α : Unit) l => ((u⁻¹ : (v608917 p)ˣ) : v608917 p) * w α l) :=
    w468377 w₀ a (by rw [hw₀]; simp)
  choose t ht using fun l => w480219 (m + 1) (w₀ l)
  let t' : A → ℕ → w702044 p := fun l c => if l = a then 0 else t l c
  let k : A × Fin (m + 1) → A := Prod.fst
  let s : A × Fin (m + 1) → v608917 p := fun j =>
      (p : v608917 p) ^ (j.2 : ℕ) * WittVector.teichmuller p (t' j.1 j.2)
  have hka : ∀ j, k j = a → s j = 0 := fun j h => by simp [k, s, t', h]
  have w602365 : ∀ l, (p : v608917 p) ^ (m + 1) ∣ w₀ l - w209872 a k s l := fun l => by
    by_cases hl : l = a
    · rw [hl, hw₀, w456455 hka, sub_self]
      exact dvd_zero _
    · have e : w209872 a k s l = ∑ c ∈ Finset.range (m + 1),
          (p : v608917 p) ^ c * WittVector.teichmuller p (t l c) := by
        rw [← Fin.sum_univ_eq_sum_range (fun c =>
            (p : v608917 p) ^ c * WittVector.teichmuller p (t l c))]
        simp [w209872, hl, k, s, t', Fintype.sum_prod_type]
      rw [e]
      exact ht l
  have w267359 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ Z (Matrix.of fun _ : Unit => w209872 a k s) (Pi.single ((), ⟨o, ho⟩) 1) := by
    exact (hξ.2.unit Z w _ (fun _ => ((u⁻¹ : (v608917 p)ˣ) : v608917 p)) w512847 hw fun _ =>
        Units.isUnit _).symm.trans
      (hξ.1.1.congr Z _ _ _ w512847 w571930 fun _ l => w602365 l)
  have w106113 : w005195 (fun α ω => w080701.v040221 p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      w005195 (fun α ω => w080701.v040221 p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => w209872 a k s)
        (Pi.single ((), Fin.last o) 1) := by
    exact (w474137.2.unit _ w _ (fun _ => ((u⁻¹ : (v608917 p)ˣ) : v608917 p)) hZ' hw fun _ =>
        Units.isUnit _).symm.trans
      (w474137.1.1.congr _ _ _ _ hZ' w571930 fun _ l => (pow_dvd_pow _ (by omega)).trans (w602365 l))
  rw [w267359, w106113]

  have key : ∀ N : ℕ, dist (w005195 (fun α ω => w080701.v040221 p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => w209872 a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => w209872 a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 ≤
      4 * (((o : ℝ) + 1) * w025060 p (w868153 U) (w868153 U) * (Fintype.card (A × Fin (m + 1)) / (N + 1))) :=
          fun N => by
    obtain ⟨V, hY, -, -⟩ := hξ.1.1.w215328 (B := Fin (N + 1) × (A × Fin (m + 1))) Z Z w512847 w512847
    have hY' : w369767 fun ω α => w080701.v040221 p (o + 1) (Sum.elim Z V α ω) :=
        w095198 hY fun _ => by omega
    have w641148 := w067274 (N := N + 1) hka
    have d₁ := w510656 hξ.2 Z (Sum.elim Z V) (fun _ => rfl) w512847 hY hka ⟨o, ho⟩
    have d₂ := w510656 w474137.2 (fun α ω => w080701.v040221 p (o + 1) (Z α ω))
      (fun α ω => w080701.v040221 p (o + 1) (Sum.elim Z V α ω)) (fun _ => rfl) hZ' hY' hka
          (Fin.last o)
    beta_reduce at d₁ d₂
    simp only [Fin.val_last] at d₁ d₂
    have m₁ := w064075 hξ.2 _ hY hka ⟨o, ho⟩
    have m₂ := w064075 w474137.2 _ hY' hka (Fin.last o)
    beta_reduce at m₁ m₂
    have w118672 : ξ (Sum.elim Z V) (w659863 a k s) (w640961 ⟨o, ho⟩ (w824943 (N + 1))) =
        w005195 (fun α ω => w080701.v040221 p (o + 1) (Sum.elim Z V α ω)) (w659863 a k s)
          (w640961 (Fin.last o) (w824943 (N + 1))) := by
      rw [m₁, m₂]
      congr 1
      have z₁ := w713428 hξ.2 _ _ hY w641148
      have z₂ := w713428 w474137.2 _ _ hY' w641148
      beta_reduce at z₁ z₂
      refine w817266 (fun b => ξ (Sum.elim Z V) (w659863 a k s) b)
        (fun b => w005195 (fun α ω => w080701.v040221 p (o + 1) (Sum.elim Z V α ω)) (w659863 a k s) b)
        (fun b b' => hξ.2.add _ _ b b' hY w641148) (fun b b' => w474137.2.add _ _ b b' hY' w641148)
            (z₁.trans z₂.symm) _ _
        (fun i => ?_) Finset.univ
      have c₁ := w193268 hξ.2 _ hY hka ⟨o, ho⟩ i
      have c₂ := w193268 w474137.2 _ hY' hka (Fin.last o) i
      beta_reduce at c₁ c₂
      rw [c₁, c₂, w258280, w258280]
      have cf := w294645 hka i (Finset.univ : Finset (A × Fin (m + 1)))
      have y₁ := w713428 hξ.2 _ _ hY cf
      have y₂ := w713428 w474137.2 _ _ hY' cf
      beta_reduce at y₁ y₂
      refine w817266 (fun b => ξ (Sum.elim Z V) (w928623 a k s i Finset.univ) b)
        (fun b => w005195 (fun α ω => w080701.v040221 p (o + 1) (Sum.elim Z V α ω))
            (w928623 a k s i Finset.univ) b)
        (fun b b' => hξ.2.add _ _ b b' hY cf) (fun b b' => w474137.2.add _ _ b b' hY' cf)
            (y₁.trans y₂.symm) _ _
        (fun α => ?_) Finset.univ
      have r₁ := w401337 hξ.2 _ _ hY cf α ⟨o, ho⟩
      have r₂ := w401337 w474137.2 _ _ hY' cf α (Fin.last o)
      beta_reduce at r₁ r₂
      rw [r₁, r₂]
      cases α with
      | none =>
        rw [w779180]
        have i₁ := w289994 hξ.2 (Sum.elim Z V) hY (w998301 a i) (.inl a) (by simp [w998301])
          (Pi.single ((), ⟨o, ho⟩) 1)
        have i₂ := w289994 w474137.2 _ hY' (w998301 a i) (.inl a) (by simp [w998301])
            (Pi.single ((), Fin.last o) 1)
        beta_reduce at i₁ i₂
        rw [i₁.2, i₂.2, S.w092956 ok.pf i₁.1 () ⟨o, ho⟩,
            S.w092956 ok.pf i₂.1 () (Fin.last o),
          Fin.val_last, ← S.w122130 (le_refl (o + 1)) (by omega : o + 1 ≤ m + 1)]
        exact congrArg (S.G (w868153 U) (o + 1) (o + 1)) (funext fun ω => by
          simp only [Function.comp_apply, w080701.w659106 (by omega : o + 1 ≤ m + 1), map_sum,
              map_mul,
            map_intCast])
      | some j =>
        have leaf : w359631 (w846462 k s (i, j)) := by
          refine ⟨.inr (i, j), .inl j.1, j.2, t' j.1 j.2,
              Sum.inr_ne_inl, by simp [w846462], by simp [w846462, k, s],
            fun β h₁ h₂ => ?_⟩
          cases β with
          | inl l =>
            have : j.1 ≠ l := fun e => h₂ (by rw [e])
            simp [w846462, k, this]
          | inr b =>
            have : b ≠ (i, j) := fun e => h₁ (by rw [e])
            simp [w846462, this]
        exact (w681908 o ho ξ w005195 hξ w474137 (Sum.elim Z V)
            (Matrix.of fun _ : Unit => w846462 k s (i, j)) hY
          (w468377 _ (.inr (i, j)) (by simp [w846462])) leaf).symm
    rw [w118672] at d₁
    set x := ξ Z (Matrix.of fun _ : Unit => w209872 a k s) (Pi.single ((), ⟨o, ho⟩) 1)
    set x' := w005195 (fun α ω => w080701.v040221 p (o + 1) (Z α ω))
        (Matrix.of fun _ : Unit => w209872 a k s)
      (Pi.single ((), Fin.last o) 1)
    set M := w005195 (fun α ω => w080701.v040221 p (o + 1) (Sum.elim Z V α ω)) (w659863 a k s)
      (w640961 (Fin.last o) (w824943 (N + 1)))
    have w881442 : dist x' x ≤ dist x' M + dist x M :=
        (dist_triangle x' M x).trans_eq (by rw [dist_comm M x])
    have two : ∀ d d₁ d₂ C : ℝ, 0 ≤ d → 0 ≤ d₁ → 0 ≤ d₂ → d ≤ d₁ + d₂ → d₁ ^ 2 = C → d₂ ^ 2 = C →
        d ^ 2 ≤ 4 * C :=
      fun d d₁ d₂ C h h₁ h₂ h₃ e₁ e₂ => by nlinarith [sq_nonneg (d₁ - d₂)]
    exact two _ _ _ _ dist_nonneg dist_nonneg dist_nonneg w881442 d₂ d₁
  by_contra w713276
  have hd : 0 < dist (w005195 (fun α ω => w080701.v040221 p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => w209872 a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => w209872 a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 :=
    pow_pos (dist_pos.2 w713276) 2
  obtain ⟨N, hN⟩ := exists_nat_gt
    (4 * (((o : ℝ) + 1) * w025060 p (w868153 U) (w868153 U) * Fintype.card (A × Fin (m + 1))) /
      dist (w005195 (fun α ω => w080701.v040221 p (o + 1) (Z α ω))
          (Matrix.of fun _ : Unit => w209872 a k s)
        (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => w209872 a k s)
            (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2)
  rw [div_lt_iff₀ hd] at hN
  have e := key N
  rw [show ∀ c : ℝ, 4 * (((o : ℝ) + 1) * w025060 p (w868153 U) (w868153 U) * (c / (N + 1))) =
      4 * (((o : ℝ) + 1) * w025060 p (w868153 U) (w868153 U) * c) / (N + 1) from fun c => by ring,
    le_div_iff₀ (by positivity)] at e
  nlinarith

end w439130.w906888
