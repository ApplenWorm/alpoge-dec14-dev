module

public import P.M11481

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w080701.v724198

variable {Δ : Type} {q r m k : ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]

theorem w401992 {X : w131897 → ZMod q} {V : w131897 → ℤ} (hX : w369767 X) (hi : Indep X V) {b : ℝ} (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    v780494 (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  simpa only [ZMod.card] using w950119 hX hi (fun v x => (((x + v).val : ℕ) : ℤ) ≠ x.val + v) fun ω => by
    convert (w043525 q (V ω)).trans (hb ω)

theorem w832242 {X : w131897 → ZMod q} {Z : w131897 → Δ} (hX : w369767 X) (hi : Indep X Z) (c : ℤ) (P : Δ → ℤ → Prop) :
    v780494 (fun ω => P (Z ω) ((X ω).val + c)) = 𝔼 a ∈ Finset.Ico c (c + q), v780494 fun ω => P (Z ω) a :=
  (w841384 hX hi fun z x => P z (x.val + c)).trans (w485665 q c fun a => v780494 fun ω => P (Z ω) a)

theorem w513994 {E : w131897 → ZMod m} {K : w131897 → ZMod k} {Z : w131897 → Δ} (hE : w369767 (v908891 E K)) (hi : Indep (v908891 E K) Z)
    (c : ℤ) (P : Δ → ℤ → Prop) : v780494 (fun ω => P (Z ω) ((E ω).val + m * (K ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), v780494 fun ω => P (Z ω) a :=
  (w841384 hE hi fun z x => P z (x.1.val + m * x.2.val + c)).trans
    (w424424 m k c fun a => v780494 fun ω => P (Z ω) a)

theorem w480219 (hk : q / m = k) {X : w131897 → ZMod q} {Z : w131897 → Δ} (hX : w369767 X) (hi : Indep X Z) :
    ∃ (E : w131897 → ZMod m) (K : w131897 → ZMod k), w369767 (v908891 E K) ∧ Indep (v908891 E K) Z ∧
      v780494 (fun ω => ((X ω).val : ℤ) ≠ (E ω).val + m * (K ω).val) ≤ m / q := by
  obtain ⟨W, hW, w603770⟩ := w264918 (ZMod m × ZMod k) hi.2.1
  have hle : m * k ≤ q := hk ▸ Nat.mul_div_le q m
  have hlt : q < m * k + m := hk ▸ Nat.lt_mul_div_succ q (NeZero.pos m)
  have hpos : 0 < m * k := Nat.mul_pos (NeZero.pos m) (NeZero.pos k)
  obtain ⟨g, hg, hτ⟩ := w841115 (V := fun ω => ((X ω).val : ℤ))
    (V' := fun ω => ((W ω).1.val + m * (W ω).2.val : ℤ)) hi.2.1 (hX.1.comp fun x => (x.val : ℤ))
    (hW.1.comp fun x => (x.1.val + m * x.2.val : ℤ)) (τ := m / q) fun A => by
      have h₁ := w832242 hX hi 0 fun z a => (z, a) ∈ A
      have h₂ := w513994 (E := fun ω => (W ω).1) (K := fun ω => (W ω).2) hW w603770 0 fun z a => (z, a) ∈ A
      simp only [add_zero, zero_add] at h₁ h₂
      rw [h₁, h₂, ← Nat.cast_mul]
      refine (le_abs_self _).trans ((w654009 (Finset.Ico_subset_Ico le_rfl (by omega))
        (Finset.nonempty_Ico.2 (by omega)) (fun _ => w814336 _) fun _ => w019106 _).trans ?_)
      simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
      gcongr
      rw [sub_le_iff_le_add']
      exact_mod_cast hlt.le
  refine ⟨fun ω => (w205776 g W ω).1, fun ω => (w205776 g W ω).2, hW.w205776 g, hg ▸ w603770.w205776 g, ?_⟩
  exact (w262259 fun _ => ne_comm).trans_le hτ

theorem w242266 (hm : m ≤ q) {X : w131897 → ZMod q} {Z : w131897 → Δ} (hX : w369767 X) (hi : Indep X Z) :
    ∃ E : w131897 → ZMod m, w369767 E ∧ Indep E Z ∧ v780494 (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, w952469, hτ⟩ := w480219 (m := m) rfl hX hi
  refine ⟨E, (w250976.1 hE).1, w838602 w952469 fun _ _ e => congrArg Prod.fst e,
    w325027 hτ fun ω e => ?_⟩
  simpa using (congrArg (Int.cast : ℤ → ZMod m) e).symm

theorem w918788 {Q : ℕ} [NeZero Q] (hk : q / Q = k) {X : w131897 → ZMod q} {Y : w131897 → ZMod r}
    (h : w369767 (v908891 X Y)) : ∃ (E : w131897 → ZMod Q) (Y' : w131897 → ZMod r) (K : w131897 → ZMod k),
      w369767 (v908891 E Y') ∧ w369767 K ∧ Indep K (v908891 E Y') ∧
      v780494 (fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val) ≤ Q / q + k / r ∧
      v780494 (fun ω => ((Y' ω).val : ℤ) ≠ (Y ω).val + (K ω).val) ≤ k / r := by
  obtain ⟨hX, hY, hi⟩ := w250976.1 h
  obtain ⟨E, K, w152082, w037459, hτ⟩ := w480219 hk hX hi
  obtain ⟨hE, hK, w522785⟩ := w250976.1 w152082
  obtain ⟨hY', w668015⟩ := w037459.symm.w381272 hY fun c => Equiv.addRight ((c.2.val : ℤ) : ZMod r)
  have hw := w401992 (V := fun ω => ((K ω).val : ℤ)) (b := k) hY
    (w667195 w037459.symm fun _ _ e => congrArg (fun c : ZMod Q × ZMod k => (c.2.val : ℤ)) e) fun ω => by
      rw [Int.cast_natCast, Nat.abs_cast]
      exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, fun ω => Y ω + (((K ω).val : ℤ) : ZMod r), K,
    w250976.2 ⟨hE, hY', (w667195 w668015 fun _ _ e => congrArg Prod.fst e).symm⟩, hK,
    w667195 (w668015.v084743 w522785).1.symm fun _ _ e => congrArg Prod.swap e,
    (w268309 fun ω h₁ h₂ => ?_).trans (add_le_add hτ hw), hw⟩
  rw [not_not] at h₁ h₂ ⊢
  rw [h₁, h₂]
  ring

section w629898
variable {A B Q : ℕ} [NeZero Q] {X : w131897 → ZMod (2 * A + 1)} {Y : w131897 → ZMod (2 * B + 1)}

open Classical in
theorem w798835 (hk : (2 * A + 1) / Q = k) (h : w369767 (v908891 X Y)) {M : ℕ} (h₁ : Q * B ≤ M) (h₂ : M ≤ Q * B + Q)
    (S : Set ℤ) : |v780494 (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, if a ∈ S then (1 : ℝ) else 0| ≤
      Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ) + (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨E, Y', -, hE, -, -, hτ, -⟩ := w918788 hk h
  have w305471 := (w672579 _ _ fun a : ℤ => a + -(A + Q * B) ∈ S).trans hτ
  have law := w513994 hE (w873154 hE.1) (-(A + Q * B)) fun _ a => a ∈ S
  have ind : ∀ a : ℤ, v780494 (fun _ => a ∈ S) = if a ∈ S then (1 : ℝ) else 0 := fun a => by
    by_cases ha : a ∈ S <;> simp [v780494, ha]
  simp only [ind] at law
  rw [law, w262259 (B := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) fun ω => by ring_nf] at w305471
  exact (abs_sub_le _ _ _).trans (add_le_add w305471 (w151519 (NeZero.pos Q) h₁ h₂
    (fun a => by positivity) fun a => by split_ifs <;> norm_num))

theorem w176550 (hk : (2 * A + 1) / Q = k) (hm : m ≤ k) (h : w369767 (v908891 X Y)) :
    ∃ E : w131897 → ZMod m, w369767 E ∧ Indep E (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ)) ∧
      v780494 (fun ω => E ω ≠ (((Y ω).val - B : ℤ) : ZMod m)) ≤
        m / k + k / (2 * B + 1 : ℕ) + 2 * (Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ)) := by
  obtain ⟨E, Y', K, -, hK, hi, hτ, hw⟩ := w918788 hk h
  obtain ⟨E₂, w463963, hi₂, hτ₂⟩ := w242266 hm hK hi
  obtain ⟨w530396, hi₃⟩ := hi₂.w381272 w463963 fun c => Equiv.subLeft (((c.2.val - B : ℤ) : ZMod m))
  obtain ⟨E', w745764, hi', hτ'⟩ := w791069 (V := fun ω => (((Y ω).val - B : ℤ) : ZMod m))
    (h.1.comp fun c => (c.1.val - A + Q * (c.2.val - B) : ℤ)) (h.1.comp fun c => ((c.2.val - B : ℤ) : ZMod m)) w530396
    (w667195 hi₃ (Y := fun ω => ((E ω).val - A + Q * ((Y' ω).val - B) : ℤ))
      fun _ _ e => congrArg (fun c : ZMod Q × ZMod (2 * B + 1) => (c.1.val - A + Q * (c.2.val - B) : ℤ)) e)
  refine ⟨E', w745764, hi', hτ'.trans (add_le_add ((w268309 fun ω h₁ h₂ => ?_).trans (add_le_add hτ₂ hw)) ?_)⟩
  · rw [not_not] at h₁ h₂ ⊢
    simp only [Equiv.subLeft_apply, h₁, h₂]
    push_cast
    ring
  · refine mul_le_mul_of_nonneg_left (w325027 hτ fun ω e => ?_) zero_le_two
    simp only [Function.comp]
    linarith

theorem w636818 (h : w369767 (v908891 X Y)) (v : ℤ) : ∃ g : w328301,
    v780494 (fun ω => w205776 g (fun ω => (((X ω).val - A : ℤ), ((Y ω).val - B : ℤ))) ω ≠
      (((X ω).val - A + v * ((Y ω).val - B) : ℤ), ((Y ω).val - B : ℤ))) ≤ |(v : ℝ)| * B / (2 * A + 1 : ℕ) := by
  obtain ⟨hX, hY, hi⟩ := w250976.1 h
  obtain ⟨g, w711106, w101366⟩ := w707265 hX hi fun y => Equiv.addRight ((v * (y.val - B) : ℤ) : ZMod (2 * A + 1))
  have hw := w401992 (V := fun ω => v * ((Y ω).val - B)) (b := |(v : ℝ)| * B) hX
    (w667195 hi fun _ _ e => by simp only [e]) fun ω => by
      have hlt := ZMod.val_lt (Y ω)
      have hb : |((Y ω).val - B : ℤ)| ≤ B := abs_le.2 ⟨by omega, by omega⟩
      rw [Int.cast_mul, abs_mul]
      gcongr
      exact_mod_cast hb
  refine ⟨g, w325027 hw fun ω e => ?_⟩
  have w417174 : X (g.1.symm ω) = X ω + (v * ((Y ω).val - B) : ℤ) := congrFun w711106 ω
  have w679729 : Y (g.1.symm ω) = Y ω := congrFun w101366 ω
  simp only [Function.comp, w417174, w679729, e]
  ring_nf
end w629898

end w357961.w080701.v724198
