module
public import P.M59532

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace w261637

section w619834
variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : v479324 (Fin z) z} {R N ι H G Λ : Type} [Fintype ι] [Fintype H] [Fintype G]
  {c c' L β ld : ℕ} {𝓦 : w614186}

lemma w355967 {ν : (R → F) → N} (h : w300739 Γ c ν) (r : ι → R) (f : ι → N → F → ℕ) (hι : w943200 z c' ι)
    (hf : ∀ j n t, f j n t ≤ L) : w300739 Γ (2 * c + 2 * (c' + L) + 410) fun ω => ∑ j, f j (ν ω) (ω (r j)) := by
  have w020316 := hz.out
  have w922698 : 1 ≤ z := by omega
  have hm : card ι * L ≤ z ^ (c' + L) := by
    rw [pow_add]; exact Nat.mul_le_mul hι (w138570 L)
  have hι' : w943200 z (c' + L) ι := hι.trans (Nat.pow_le_pow_right w922698 (by omega))
  have := h.sum' (fun j => some (r j)) f hι' le_rfl (m := z ^ (c' + L)) (fun n b => (Finset.sum_le_card_nsmul _ _ _
    fun j _ => hf j n (b j)).trans (by simpa using hm)) (by positivity)
  refine this.mono ?_ le_rfl
  calc 2 * z ^ (c' + L) ≤ z * z ^ (c' + L) := Nat.mul_le_mul_right _ w020316
    _ = z ^ (c' + L + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right w922698 (by omega)

lemma w449391 : w943200 z (card H + 4) (w803620 z H) := by
  have w020316 := hz.out
  have h1 : card H ≤ z ^ card H := (Nat.lt_pow_self (by omega)).le
  show card (w803620 z H) ≤ _
  simp only [w803620, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit]
  calc z * card H * (2 + 1) ≤ z * z ^ card H * (z * z) := by gcongr; nlinarith
    _ ≤ z ^ (card H + 4) := by
      rw [show card H + 4 = 1 + card H + 2 + 1 by ring, pow_add, pow_add, pow_add, pow_one, pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)

lemma w639090 (h β ld : ℕ) (s : w599270) : w469127 h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [w469127]

private lemma w563192 : w943200 z (2 * card H + card (H × G) + 10) ((H × G) × Fin z) := by
  have w020316 := hz.out
  show card ((H × G) × Fin z) ≤ _
  rw [Fintype.card_prod (H × G), Fintype.card_fin]
  calc card (H × G) * z ≤ z ^ card (H × G) * z := by gcongr; exact (Nat.lt_pow_self (by omega)).le
    _ = z ^ (card (H × G) + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

private lemma w212116 : w943200 z (2 * card H + card (H × G) + 10) (w803620 z H ⊕ Option (Fin z × H)) := by
  have w020316 := hz.out
  have hX : card (w803620 z H) ≤ z ^ (card H + 4) := w449391
  have hY : card (Fin z × H) ≤ card (w803620 z H) := by
    simp only [w803620, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_unit]; omega
  have h1 : 1 ≤ z ^ (card H + 4) := Nat.one_le_pow _ _ (by omega)
  show card (w803620 z H ⊕ Option (Fin z × H)) ≤ _
  rw [Fintype.card_sum, Fintype.card_option]
  calc card (w803620 z H) + (card (Fin z × H) + 1) ≤ z ^ 2 * z ^ (card H + 4) := by
        nlinarith [Nat.pow_le_pow_left w020316 2]
    _ = z ^ (card H + 6) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

variable {r : (R → F) → ℕ} (hr : w300739 Γ c r) (w320200 : w803620 z H → R)
include hr

lemma w590604 : w300739 Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => ∑ i, w405013 β ld (r ω) (fun i => ω (w320200 i)) i := by
  refine w355967 hr w320200 (fun i n t => if i.1.1 < n ∧ t = 1 then w469127 (card H) β ld (w722579 i.2) else 0) w449391
    fun i n t => ?_
  split_ifs
  exacts [w639090 .., Nat.zero_le _]

lemma w021782 (i : w803620 z H) : w300739 Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => v187697 (w405013 β ld (r ω) fun i => ω (w320200 i)) i := by
  refine w355967 hr w320200 (fun j n t => if Fintype.equivFin _ j < Fintype.equivFin _ i then
    if j.1.1 < n ∧ t = 1 then w469127 (card H) β ld (w722579 j.2) else 0 else 0) w449391 fun j n t => ?_
  split_ifs
  exacts [w639090 .., Nat.zero_le _, Nat.zero_le _]


lemma w942224 (i : Option (Fin z × H)) : w300739 Γ (2 * c + 2 * card H + 2000) fun ω => w757149 (r ω) (fun i => ω (w320200 i)) i := by
  cases i with
  | none =>
    have := (hr.w361913 w320200 (fun j n t => ¬ j.1.1 < n ∧ t = 1) w449391).map (· ≠ 0)
    refine (this.mono ?_).congr fun ω => ?_
    · omega
    · simp only [w757149]; congr 2; ext; simp
  | some j =>
    exact ((hr.v908891 (w300739.v361912 fun t : Bool ⊕ Unit => w300739.v377247 (Γ := Γ) (w320200 (j, t)))).map
      fun p => j.1 < p.1 ∧ ¬ w751010 p.2).mono (by simp; omega)

lemma w297556 (fl : G → Equiv.Perm H) (A : H → w767177 𝓦.W H G β ld) (w144888 : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : w803620 z H ⊕ Option (Fin z × H)) : w300739 Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω => w747886 fl A w144888 (r ω) (fun i => ω (w320200 i)) v i := by
  cases i with
  | inl i =>
    exact ((hr.v908891 ((w300739.v377247 (Γ := Γ) (w320200 i)).v908891 (w021782 hr w320200 (β := β) (ld := ld) i))).map fun p =>
      w166318 (v859438 fl) (fun v w => A i.1.2 (w722579 i.2) v fun l => w (l.map (w144888 v i.1) id))
        (i.1.1 < p.1 ∧ p.2.1 = 1) p.2.2 v).mono (by omega)
  | inr i =>
    have := (w942224 hr w320200 i).map fun p (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) => (v777704 (¬ p) : w654877)
    exact this.mono (by omega)
end w619834

section w351979
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {w501155 : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

abbrev w702901 (w501155 : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim w501155 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma w379929 {ω} (h : w767388 σ (w702901 w501155 U i) ω) (c : Bool) : o097893 (fun u : U => ω (.inr (u, .inl c)) = 1) ≤ σ := by
  refine le_trans ?_ (h (i, c))
  refine Finset.card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun u hu => ?_) fun u _ v _ e => ?_
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨by simp [w702901], hu⟩
  · simpa using e

lemma w986171 {ω} (h : w767388 σ (w702901 w501155 (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, w797592 (r o) (fun i : w803620 z H => ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  calc ∑ o, w797592 (r o) (fun i : w803620 z H => ω (.inr ((o, i.1), i.2)))
      ≤ ∑ o, ∑ j : Fin z × H, ∑ c : Bool, (if ω (.inr ((o, j), .inl c)) = 1 then 1 else 0) := by
        gcongr with o
        rw [w797592, w088442, Fintype.sum_prod_type]
        gcongr with j _ c
        split_ifs <;> simp_all
    _ = ∑ c : Bool, ∑ u : X' × Fin z × H, (if ω (.inr (u, .inl c)) = 1 then 1 else 0) := by
        conv_rhs => rw [Finset.sum_comm, Fintype.sum_prod_type]
    _ ≤ ∑ _c : Bool, σ := by
        gcongr with c
        rw [← w088442]
        exact w379929 h c
    _ = 2 * σ := by simp

lemma w949211 {β ld : ℕ} {ω} (h : w767388 σ (w702901 w501155 (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, w405013 β ld (r o) (fun i : w803620 z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  set w573381 := fun o => w797592 (r o) (fun i : w803620 z H => ω (.inr ((o, i.1), i.2)))
  have key : ∀ o, (∑ j, w405013 β ld (r o) (fun i : w803620 z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * w573381 o := by
    intro o
    have h1 := w289836 (β := β) (ld := ld) (r := r o) fun i : w803620 z H => ω (.inr ((o, i.1), i.2))
    have h2 : w573381 o ≤ 2 * z * card H :=
      (w633090 _).trans (by have := hr o; nlinarith)
    set S := ∑ j, w405013 β ld (r o) (fun i : w803620 z H => ω (.inr ((o, i.1), i.2))) j
    set a := r o * card H * (ld + 1)
    set B := 2 * β * card H
    have h3 : (B * w573381 o) ^ 2 ≤ B ^ 2 * (2 * z * card H) * w573381 o := by
      rw [mul_pow, sq (w573381 o), mul_assoc]; gcongr
    change S ≤ a + B * w573381 o at h1
    have h4 : (a + B * w573381 o) ^ 2 ≤ 2 * a ^ 2 + 2 * (B * w573381 o) ^ 2 := by
      zify; nlinarith [sq_nonneg ((a : ℤ) - B * w573381 o)]
    nlinarith [Nat.pow_le_pow_left h1 2]
  calc _ ≤ ∑ o, (2 * (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * w573381 o) :=
        Finset.sum_le_sum fun o _ => key o
    _ = 2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * ∑ o, w573381 o := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        have := w986171 h r
        have : 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * ∑ o, w573381 o ≤
            2 * (2 * β * card H) ^ 2 * (2 * z * card H) * (2 * σ) := by gcongr
        nlinarith
end w351979

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]

def w304857 {W Λ : Type} {z β : ℕ} (w144888 : H → Fin z × H → Bool × Fin β → Λ) (r : ℕ) (x : H → Λ → W) : Prop :=
  ∀ u : Fin z × H, u.1 < r → ∀ v t, x v (w144888 v u (true, t)) = x (v + u.2) (w144888 (v + u.2) u (false, t))

theorem w223120 (fl : G → Equiv.Perm H) (β ld c : ℕ) : ∃ c', c ≤ c' ∧ ∀ (𝒜 : w892357) (X X' R Λ : Type) [Fintype X]
    [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) (w501155 : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.w435135 → 𝒜.W) → w654877) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (r : X' → (R → F) → ℕ)
    (w144888 : H → Fin 𝒜.z × H → Bool × Fin β → Λ) (N N' : ℕ), 𝒜.v364617 → 𝒜.k < 𝒜.km →
    w619460 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → v162585 𝒜.P 𝒜.k 𝒜.f w501155 V → (∀ o, w300739 𝒜.Γ c (r o)) →
    (∀ o κ, c' * r o κ ≤ 𝒜.z) → card R ≤ 𝒜.nb → card X * 𝒜.Γ.v115716 c' ≤ 𝒜.nb →
    (∀ κ, w767388 𝒜.σ₁ w501155 κ → ∑ o, (r o κ + 1) ≤ N') →
    v568754 𝒜 c N (w767388 𝒜.σ₁ w501155) V (fun κ a => v777704 (q κ a ∧ ∀ o, w304857 w144888 (r o κ) fun v => a (ε (o, v)))) →
    ∃ (R' Λ' : Type) (_ : Fintype R') (_ : Fintype Λ') (w980239 : R' → Option (ℕ × Bool))
      (V' : (R' → F) → (𝒜.w435135 → 𝒜.W) → w654877) (ι : R → R') (μ : Λ → Λ') (M : X' → (R' → F) → ℕ)
      (cm : H → (H × G) × Fin 𝒜.z → Λ'), card R' ≤ card R + 3 * card X * 𝒜.z ∧ v162585 𝒜.P (𝒜.k + 1) 𝒜.f w980239 V' ∧
      (∀ ω, w767388 𝒜.σ₁ w980239 ω → w767388 𝒜.σ₁ w501155 fun i => ω (ι i)) ∧ (∀ o, w300739 𝒜.Γ c' (M o)) ∧
      (∀ o ω, M o ω ≤ c' * r o fun i => ω (ι i)) ∧
      (∀ ω, w767388 𝒜.σ₁ w980239 ω → ∑ o, M o ω ^ 2 ≤
        2 * ∑ o, ((r o fun i => ω (ι i)) * card H * (ld + 1)) ^ 2 + c' * (𝒜.z * 𝒜.σ₁)) ∧
      v568754 (𝒜.next 1) c' (N + c' * N') (w767388 𝒜.σ₁ w980239) V' fun ω (a : X → Λ' → 𝒜.W) =>
        v777704 (q (fun i => ω (ι i)) (fun x l => a x (μ l)) ∧
          ∀ o, w265480 (w372381 fl) (fun _ => M o ω) fun v s => a (ε (o, v)) (cm v s)) := by
  classical
  refine ⟨c + (3 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 2000) + 4 * card H + card (H × G) + 20 +
    card H * (ld + 1 + 4 * β * card H) +
    card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) +
    8 * card H * (2 * β * card H) ^ 2, by omega, ?_⟩
  intro 𝒜 X X' R Λ _ _ _ _ ε w501155 V q r w144888 N N' w112801 hk w921091 w627135 w455734 w505982 h1 h2 hN' hst
  have := 𝒜.hz
  have w020316 := 𝒜.hz.out
  set L := card H * (ld + 1 + 4 * β * card H) with hL
  set n₁ := card H * (card H * card G * L + 4 * card H + 1) with hn₁
  set c₁ := 3 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 2000 with hc₁
  set K := 8 * card H * (2 * β * card H) ^ 2 with hK
  generalize hc' : c + c₁ + 4 * card H + card (H × G) + 20 + L + n₁ + K = c' at w505982 h2 ⊢
  have hX : card X = card X' * card H := by rw [← Fintype.card_prod]; exact (Fintype.card_congr ε).symm
  have w100591 : 𝒜.z ≤ 𝒜.Γ.v115716 c' :=
    le_trans (le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ c'))) w016631
  have hD : 𝒜.𝓕.D = 𝒜.P.w196953.D := w112801.1
  choose A hA w552858 using w921091
  have hst' : v568754 𝒜 c N (w767388 𝒜.σ₁ w501155) V fun κ a => v777704 (q κ a) * ∏ u : X' × Fin 𝒜.z × H,
      v777704 ((u.2.1 : ℕ) < r u.1 κ → ∀ v t, a (ε (u.1, v)) (w144888 v u.2 (true, t)) =
        a (ε (u.1, v + u.2.2)) (w144888 (v + u.2.2) u.2 (false, t))) :=
    hst.congr fun κ a => by
      rw [w781523, w123454]
      exact w279204 ⟨fun h => ⟨h.1, fun o j => h.2 (o, j)⟩, fun h => ⟨h.1, fun u => h.2 u.1 u.2⟩⟩
  have hg : ∀ κ (a : X → Λ → 𝒜.W) (u : X' × Fin 𝒜.z × H),
      w279396 𝒜.P.w196953.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p ((u.2.1 : ℕ) < r u.1 κ → ∀ v t, a (ε (u.1, v)) (w144888 v u.2 (true, t)) =
        a (ε (u.1, v + u.2.2)) (w144888 (v + u.2.2) u.2 (false, t)))
      (fun s => if (u.2.1 : ℕ) < r u.1 κ then
        w065218 (𝓦 := 𝒜.w020218) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (w144888 v u.2 t)) s else v777704 (s = none)) := by
    intro κ a u
    by_cases hact : (u.2.1 : ℕ) < r u.1 κ
    · simp only [hact, ite_true, true_imp_iff]
      rw [← hD]
      exact hA u.2.2 fun v t => a (ε (u.1, v)) (w144888 v u.2 t)
    · simp only [hact, ite_false, false_imp_iff]
      exact w279396.v125779 _
  have h3 : card (X' × Fin 𝒜.z × H) ≤ 𝒜.nb := by
    refine le_trans ?_ h2
    rw [hX, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    calc card X' * (𝒜.z * card H) = card X' * card H * 𝒜.z := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ w100591
  obtain ⟨V', w361113, w508644⟩ := v568754.v791119 (U := X' × Fin 𝒜.z × H) (B := Unit) w112801 hk w627135 q _ _
    (fun κ a u b => v775217 ((u.2.1 : ℕ) < r u.1 κ)
      (w065218 (𝓦 := 𝒜.w020218) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (w144888 v u.2 t))) b)
    hg (fun κ a u s => by convert w521990 _ _ s) (fun κ a u b h0 h1 => w986312 _ _ h0 h1) h1
    (le_trans (Nat.mul_le_mul_left _ (w881320 (by omega))) h2) h3 hst'
  have : Nonempty H := ⟨0⟩
  have w216564 : v568754 (𝒜.next 1) c N (w767388 𝒜.σ₁ (w702901 w501155 (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k))) V'
      fun ω (a : X → Λ → 𝒜.W) => v777704 (q (fun i => ω (.inl i)) a) * ∏ _u : Unit, ∏ o : X',
        (fun x : H → Λ → 𝒜.W => ∏ j : Fin 𝒜.z × H, v775217 ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (w065218 (𝓦 := (𝒜.next 1).w020218) fl (A j.2) fun v t => x v (w144888 v j t)) fun t => ω (.inr ((o, j), t)))
          fun v => a (ε (o, v)) :=
    w508644.congr fun ω a => by
      rw [Fintype.prod_unique, Fintype.prod_prod_type]
      rfl
  have hA' : ∀ q s v, (𝒜.next 1).w020218.w588642 _ (A q s v) := w552858
  have w075934 : ∀ o (ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F),
      ∑ i, w405013 β ld (r o fun i => ω (.inl i)) (fun i : w803620 𝒜.z H => ω (.inr ((o, i.1), i.2))) i ≤
        c' * r o fun i => ω (.inl i) :=
    fun o ω => (w307268 _).trans (Nat.mul_le_mul_right _ (by omega))
  have w802905 : ∀ (_ : Unit) o v (s : (H × G) × Fin 𝒜.z), w300739 𝒜.Γ c₁ fun ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F =>
      (∃ b, w372381 fl s.1 b = v) ∧ (s.2 : ℕ) <
        ∑ i, w405013 β ld (r o fun i => ω (.inl i)) (fun i : w803620 𝒜.z H => ω (.inr ((o, i.1), i.2))) i := by
    intro _ o v s
    refine ((w590604 (β := β) (ld := ld) ((w455734 o).comp Sum.inl)
      (fun i : w803620 𝒜.z H => Sum.inr ((o, i.1), i.2))).map fun n => (∃ b, w372381 fl s.1 b = v) ∧ (s.2 : ℕ) < n).mono ?_
    omega
  have w538570 : ∀ (_ : Unit) o v (i : w803620 𝒜.z H ⊕ Option (Fin 𝒜.z × H)),
      w300739 𝒜.Γ c₁ fun ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F =>
        w747886 (𝓦 := (𝒜.next 1).w020218) fl A w144888 (r o fun i => ω (.inl i)) (fun i : w803620 𝒜.z H => ω (.inr ((o, i.1), i.2))) v i := by
    intro _ o v i
    refine (w297556 (𝓦 := (𝒜.next 1).w020218) (β := β) (ld := ld) ((w455734 o).comp Sum.inl) (fun i : w803620 𝒜.z H => Sum.inr ((o, i.1), i.2)) fl A w144888 v i).mono ?_
    omega
  have w815993 : ∀ (_ : Unit) o (ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F),
      w197049 (𝓦 := (𝒜.next 1).w020218) (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) *
               ((r o fun i => ω (.inl i)) + 1)) (w372381 fl)
        (fun _ => ∑ i, w405013 β ld (r o fun i => ω (.inl i)) (fun i : w803620 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
        (fun x : H → Λ → 𝒜.W => ∏ j : Fin 𝒜.z × H, v775217 ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (w065218 (𝓦 := (𝒜.next 1).w020218) fl (A j.2) fun v t => x v (w144888 v j t)) fun t => ω (.inr ((o, j), t)))
        (id : (H × G) × Fin 𝒜.z → _)
        (fun v (s : (H × G) × Fin 𝒜.z) => (∃ b, w372381 fl s.1 b = v) ∧ (s.2 : ℕ) <
          ∑ i, w405013 β ld (r o fun i => ω (.inl i)) (fun i : w803620 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
        (w747886 (𝓦 := (𝒜.next 1).w020218) fl A w144888 (r o fun i => ω (.inl i))
          fun i : w803620 𝒜.z H => ω (.inr ((o, i.1), i.2))) :=
    fun _ o ω => w420536 (𝓦 := (𝒜.next 1).w020218) (r := r o fun i => ω (.inl i)) fl A hA' w144888
      (fun i : w803620 𝒜.z H => ω (.inr ((o, i.1), i.2))) ((w075934 o ω).trans (w505982 o _))
  have hU : w943200 𝒜.z (2 * card H + card (H × G) + 10) ((H × G) × Fin 𝒜.z) := w563192
  have hC : w943200 𝒜.z (2 * card H + card (H × G) + 10) (w803620 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) := w212116
  have hrw := v568754.w120991 (𝒜 := 𝒜.next 1) (Q := Unit) (w309906 := X') (w657451 := H) (P := H × G) (en := w372381 fl)
    (U := (H × G) × Fin 𝒜.z) (C' := w803620 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (c₁ := c₁)
    (c₂ := 2 * card H + card (H × G) + 10)
    (N' := card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * N')
    hU hC (fun _ v o => ε (o, v)) (fun _ v o o' e => by simpa using ε.injective e) id
    (m := fun _ o ω => card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) *
      ((r o fun i => ω (.inl i)) + 1))
    (ld := fun _ o ω _ => ∑ i, w405013 β ld (r o fun i => ω (.inl i)) (fun i : w803620 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
    (g := fun _ o ω (x : H → Λ → 𝒜.W) => ∏ j : Fin 𝒜.z × H, v775217 ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (w065218 (𝓦 := (𝒜.next 1).w020218) fl (A j.2) fun v t => x v (w144888 v j t)) fun t => ω (.inr ((o, j), t)))
    (lv := fun _ o ω v (s : (H × G) × Fin 𝒜.z) => (∃ b, w372381 fl s.1 b = v) ∧ (s.2 : ℕ) <
          ∑ i, w405013 β ld (r o fun i => ω (.inl i)) (fun i : w803620 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
    (op' := fun _ o ω => w747886 (𝓦 := (𝒜.next 1).w020218) fl A w144888 (r o fun i => ω (.inl i))
          fun i : w803620 𝒜.z H => ω (.inr ((o, i.1), i.2)))
    (w528174 := fun ω (a : X → Λ → 𝒜.W) => v777704 (q (fun i => ω (.inl i)) a))
    (V := V') (c := c) (N := N) (w161820 := w767388 𝒜.σ₁ (w702901 w501155 (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k)))
    w802905 w538570 w815993 (fun ω hω => by
      rw [Fintype.sum_unique, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (hN' _ (w767388.v088443 hω))) w216564
  have w354342 : card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) ≤ c' := by
    rw [← hc', hn₁, hL]; omega
  refine ⟨R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit), Λ ⊕ (Unit × H) × ((H × G) × Fin 𝒜.z), inferInstance,
    inferInstance, w702901 w501155 (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k), V', Sum.inl, Sum.inl,
    fun o ω => ∑ i, w405013 β ld (r o fun i => ω (.inl i)) (fun i : w803620 𝒜.z H => ω (.inr ((o, i.1), i.2))) i,
    fun v s => .inr (((), v), s), ?_, w361113, fun ω hω => w767388.v088443 hω, fun o => ?_, fun o ω => w075934 o ω,
    fun ω hω => ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, hX]
    apply le_of_eq; ring
  · refine (w590604 (β := β) (ld := ld) ((w455734 o).comp Sum.inl)
      (fun i : w803620 𝒜.z H => Sum.inr ((o, i.1), i.2))).mono ?_
    omega
  · refine (w949211 (β := β) (ld := ld) hω (fun o => r o fun i => ω (.inl i))
      fun o => le_trans (Nat.le_mul_of_pos_left _ (by omega)) (w505982 o _)).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · refine (hrw.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ w354342) _)).congr fun ω a => ?_
    · rw [show card (Unit × H) = card H by simp]; omega
    · rw [w123454]
      exact w279204 ⟨fun h => ⟨h.1, fun _ o => h.2 o⟩, fun h => ⟨h.1, fun o => h.2 () o⟩⟩

end w261637

end
end w357961.v810778.v900361
