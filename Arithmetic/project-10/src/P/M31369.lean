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
    (hf : ∀ j n t, f j n t ≤ L) : w300739 Γ (2 * c + 2 * (c' + L) + 410) fun ω => ∑ j, f j (ν ω) (ω (r j)) :=
  (h.sum' (fun j => some (r j)) f (hι.mono (Nat.le_add_right _ L)) le_rfl
    (fun n b => (sum_le_card_nsmul _ _ _ fun j _ => hf j n _).trans (w029762 hι (w138570 L)))
    (w150855 (c := 0) zero_le)).mono ((w029762 (w138570 2) le_rfl).trans (w150855 (by omega))) le_rfl

lemma w449391 : w943200 z (card H + 4) (w803620 z H) :=
  (w943200.v227210 (w943200.v227210 w943200.fin (w943200.w220534 H)) (w943200.w220534 (Bool ⊕ Unit))).mono (by simp; omega)

lemma w639090 (h β ld : ℕ) (s : w599270) : w469127 h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [w469127]

variable {r : (R → F) → ℕ} (hr : w300739 Γ c r) (w320200 : w803620 z H → R)
include hr

lemma w590604 : w300739 Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => ∑ i, w405013 β ld (r ω) (fun i => ω (w320200 i)) i :=
  w355967 hr w320200 (fun i n t => if i.1.1 < n ∧ t = 1 then w469127 (card H) β ld (w722579 i.2) else 0) w449391
    fun i n t => by split_ifs; exacts [w639090 .., zero_le]

lemma w021782 (i : w803620 z H) : w300739 Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => v187697 (w405013 β ld (r ω) fun i => ω (w320200 i)) i :=
  w355967 hr w320200 (fun i' n t => if Fintype.equivFin _ i' < Fintype.equivFin _ i then
    (if i'.1.1 < n ∧ t = 1 then w469127 (card H) β ld (w722579 i'.2) else 0) else 0) w449391
    fun i n t => by split_ifs; exacts [w639090 .., zero_le, zero_le]

lemma w942224 (i : Option (Fin z × H)) : w300739 Γ (2 * c + 2 * card H + 2000) fun ω => w757149 (r ω) (fun i => ω (w320200 i)) i := by
  rcases i with _ | j
  · have h := (hr.w361913 w320200 (fun i n t => ¬ i.1.1 < n ∧ t = 1) w449391).map (· ≠ 0)
    exact (h.mono (by omega)).congr fun ω => by simp [w757149]
  · exact ((hr.v908891 (w300739.v361912 fun t => w300739.v377247 (w320200 (j, t)))).map fun s => j.1 < s.1 ∧ ¬ w751010 s.2).mono
      (by simp; omega)

lemma w297556 (fl : G → Equiv.Perm H) (A : H → w767177 𝓦.W H G β ld) (w144888 : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : w803620 z H ⊕ Option (Fin z × H)) : w300739 Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω => w747886 fl A w144888 (r ω) (fun i => ω (w320200 i)) v i := by
  rcases i with i | i
  · exact (((hr.v908891 (w300739.v377247 (w320200 i))).v908891 (w021782 (β := β) (ld := ld) hr w320200 i)).map fun s =>
      w166318 (z := z) (v859438 fl) (fun v w => A i.1.2 (w722579 i.2) v fun l => w (l.map (w144888 v i.1) id))
        (i.1.1 < s.1.1 ∧ s.1.2 = 1) s.2 v).mono (by omega)
  · exact ((w942224 hr w320200 i).map fun (s : Prop) (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) => (v777704 (¬ s) : w654877)).mono (by omega)
end w619834

section w351979
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {w501155 : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

abbrev w702901 (w501155 : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim w501155 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma w793301 {ω} (h : w767388 σ (w702901 w501155 U i) ω) : w767388 σ w501155 fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)

lemma w379929 {ω} (h : w767388 σ (w702901 w501155 U i) ω) (c : Bool) : o097893 (fun u : U => ω (.inr (u, .inl c)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, c))

lemma w986171 {ω} (h : w767388 σ (w702901 w501155 (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, w797592 (r o) (fun i : w803620 z H => ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  have k : ∀ o, w797592 (r o) (fun i : w803620 z H => ω (.inr ((o, i.1), i.2))) ≤
      ∑ c : Bool, o097893 fun j : Fin z × H => ω (.inr ((o, j), .inl c)) = 1 := fun o =>
    (w623061 fun _ h => h.2).trans_eq (by simp only [w088442]; exact Fintype.sum_prod_type_right _)
  refine (sum_le_sum fun o _ => k o).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ σ fun c _ => ?_).trans_eq (by simp)
  exact (w388438 fun u : X' × Fin z × H => ω (.inr (u, .inl c)) = 1).ge.trans (w379929 h c)

lemma w949211 {β ld : ℕ} {ω} (h : w767388 σ (w702901 w501155 (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, w405013 β ld (r o) (fun i : w803620 z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  have k := w986171 h r
  calc _ ≤ ∑ o, (2 * (r o * card H * (ld + 1)) ^ 2 + 4 * card H * (2 * β * card H) ^ 2 * z *
        w797592 (r o) fun i : w803620 z H => ω (.inr ((o, i.1), i.2))) := sum_le_sum fun o _ => by
        refine ((Nat.pow_le_pow_left (w289836 _) 2).trans add_sq_le).trans ?_
        have := (w633090 (r := r o) fun i : w803620 z H => ω (.inr ((o, i.1), i.2))).trans
          (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (hr o)))
        generalize w797592 (r o) (fun i : w803620 z H => ω (.inr ((o, i.1), i.2))) = f at this ⊢
        rw [mul_add, mul_pow _ f]
        have := Nat.mul_le_mul_left (2 * (2 * β * card H) ^ 2 * f) this
        nlinarith
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ k).trans_eq (by ring)) _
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
  obtain ⟨L, hL⟩ : ∃ L, L = card H * (ld + 1 + 4 * β * card H) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = card H * (card H * card G * L + 4 * card H + 1) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = c + c₁ + 4 * card H + card (H × G) + 20 + L + n₁ +
    8 * card H * (2 * β * card H) ^ 2 := ⟨_, rfl⟩
  refine ⟨c', by omega, fun 𝒜 X X' R Λ _ _ _ _ ε w501155 V q r w144888 N N' ok hk hH hR hr hz h1 h2 hN h => ?_⟩
  choose A hA hA' using hH
  have hX : card X = card X' * card H := by rw [← Fintype.card_congr ε, Fintype.card_prod]
  have hU : card (X' × Fin 𝒜.z × H) = card X * 𝒜.z := by simp [hX]; ring
  have w922698 : 𝒜.z ≤ 𝒜.Γ.v115716 c' := ((pow_one _).ge.trans w016631).trans (w881320 (by omega))
  obtain ⟨V', hR', s1⟩ := v568754.v791119 (U := X' × Fin 𝒜.z × H) (B := Unit) ok hk hR q
    (fun κ a u => u.2.1 < r u.1 κ → ∀ v t, a (ε (u.1, v)) (w144888 v u.2 (true, t)) =
      a (ε (u.1, v + u.2.2)) (w144888 (v + u.2.2) u.2 (false, t)))
    (fun κ a u s => if u.2.1 < r u.1 κ then
      w065218 (𝓦 := (𝒜.next 1).w020218) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (w144888 v u.2 t)) s else v777704 (s = none))
    (fun κ a u => v775217 (u.2.1 < r u.1 κ)
      (w065218 (𝓦 := (𝒜.next 1).w020218) fl (A u.2.2) fun v t => a (ε (u.1, v)) (w144888 v u.2 t)))
    (fun κ a u => by
      by_cases hu : u.2.1 < r u.1 κ
      · simp only [hu, ite_true, forall_const]
        exact ok.1 ▸ hA u.2.2 fun v t => a (ε (u.1, v)) (w144888 v u.2 t)
      · simpa only [hu, ite_false, false_imp_iff] using w279396.v125779 𝒜.p)
    (fun κ a u s => by convert w521990 _ _ s) (fun κ a u b => w986312 _ _) h1
    ((Nat.mul_le_mul_left _ (w881320 (by omega))).trans h2) (hU ▸ (Nat.mul_le_mul_left _ w922698).trans h2)
    (h.congr fun κ a => by simp only [w781523, w123454, w304857, Prod.forall])
  let w320200 : X' → w803620 𝒜.z H → R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) := fun o i => .inr ((o, i.1), i.2)
  let M : X' → (R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F) → ℕ := fun o ω =>
    ∑ i, w405013 β ld (r o fun i => ω (.inl i)) (fun i => ω (w320200 o i)) i
  have hM : ∀ o ω, M o ω ≤ c' * r o fun i => ω (.inl i) := fun o ω =>
    (w307268 _).trans (Nat.mul_le_mul_right _ (by omega))
  have w580566 : ∀ o, w300739 𝒜.Γ c₁ (M o) := fun o => (w590604 ((hr o).comp Sum.inl) (w320200 o)).mono (by omega)
  have s2 := v568754.w120991 (𝒜 := 𝒜.next 1) (Q := Unit) (en := w372381 fl) (c₂ := 2 * card H + card (H × G) + 10)
    (U := (H × G) × Fin 𝒜.z) (C' := w803620 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (N' := n₁ * N')
    (w528174 := fun ω a => v777704 (q (fun i => ω (.inl i)) a)) ((w943200.v227210 (w943200.w220534 _) w943200.fin).mono (by omega))
    ((w943200.v078602 w449391 (show w943200 𝒜.z (1 + card H + 0 + 1) (Option (Fin 𝒜.z × H)) by
      rw [w943200, Fintype.card_option]
      exact w647501 (c := 1 + card H) (c' := 0) (w943200.v227210 w943200.fin (w943200.w220534 H)) (pow_zero _).ge)).mono (by omega))
    (fun _ v o => ε (o, v)) (fun _ _ _ _ h => congrArg Prod.fst (ε.injective h)) id
    (fun _ o v s => (w580566 o).map fun m => (∃ c, w372381 fl s.1 c = v) ∧ s.2 < m)
    (fun _ o v i => hc₁ ▸ w297556 (𝓦 := (𝒜.next 1).w020218) ((hr o).comp Sum.inl) (w320200 o) fl A w144888 v i)
    (fun _ o ω => w420536 (𝓦 := (𝒜.next 1).w020218) fl A hA' w144888 (fun i => ω (w320200 o i)) ((hM o ω).trans (hz ..)))
    (fun ω hω => by
      rw [Fintype.sum_unique, ← hL, ← hn₁, ← mul_sum]
      exact Nat.mul_le_mul_left _ (hN _ (w793301 hω)))
    (s1.congr fun ω a => by simp only [Fintype.prod_unique, Fintype.prod_prod_type (α₁ := X')]; rfl)
  refine ⟨_, _, _, _, _, V', Sum.inl, Sum.inl, M, fun v s => .inr (((), v), s), ?_, hR', fun ω => w793301,
    fun o => (w580566 o).mono (by omega), hM, fun ω hω => ?_,
    (s2.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)).congr fun ω a => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod _ (Bool ⊕ Unit), hU]; simp; ring_nf; rfl
  · exact (w949211 hω _ fun o => (Nat.le_mul_of_pos_left _ (by omega)).trans (hz o _)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  · rw [Fintype.card_prod Unit, Fintype.card_unit]; omega
  · simp only [w123454, Unique.forall_iff, id]; rfl

end w261637

end
end w357961.v810778.v900361
