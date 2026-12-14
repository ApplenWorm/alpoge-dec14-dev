module

public import P.M26311

@[expose] public section

namespace w357961.v810778.w877358
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

variable {J P P' C Kv w730184 I : Type} [Fintype J] {s b T : ℕ}

section
variable {O G : Type} {Ψ : O → Option (G × P)} (ρ : P ↪ P')

def rename (Ψ : O → Option (G × P)) (o : O) : Option (G × P') := (Ψ o).map (Prod.map id ρ)

lemma v789959 {o : O} {g : G} {p' : P'} : rename ρ Ψ o = some (g, p') ↔ ∃ p, Ψ o = some (g, p) ∧ ρ p = p' := by
  unfold rename
  rcases Ψ o with _ | ⟨g', p⟩
  · simp
  · simp only [Option.map_some, Prod.map, id, Option.some.injEq, Prod.mk.injEq]; grind

lemma w356089.rename (h : w356089 Ψ) : w356089 (rename ρ Ψ) := by
  rintro a b ⟨g, p⟩ e e'
  obtain ⟨p, e1, rfl⟩ := (v789959 ρ).1 e
  obtain ⟨p', e2, w694113⟩ := (v789959 ρ).1 e'
  exact h _ _ _ e1 (ρ.injective w694113 ▸ e2)

variable [Fintype O] (v : O → F) (g : G)
lemma w600012 (p : P) : v481252 (rename ρ Ψ) v (g, ρ p) = v481252 Ψ v (g, p) := w690476 fun _ => by simp [v789959]
lemma w724416 {p' : P'} (h : ¬ ∃ p, ρ p = p') : v481252 (rename ρ Ψ) v (g, p') = 0 :=
  w108739 fun _ e => h (((v789959 ρ).1 e).imp fun _ => And.right)
end

lemma w366161.rename [Fintype P'] [Fintype C] [Fintype Kv] {w767388 : (v188849 T × J → C → F) → Prop}
    {Ψ : (v188849 T × J → C → F) → v188849 T × J → Option (v188849 T × P)} (h : w366161 Kv s w767388 Ψ) (ρ : P ↪ P') :
    w366161 Kv (s + card P' * (card C + card Kv)) w767388 fun c => rename ρ (Ψ c) := by
  have h1 := w673907 (f := fun (y : (J ⊕ P') × (C ⊕ Kv) → F) (i : (J ⊕ P) × (C ⊕ Kv)) => y (i.1.map id ρ, i.2))
    h fun _ => w843220.v910903 _
  have h2 := v708981.loc (T := T) (w624417 fun i : P' × (C ⊕ Kv) => w722664 (ι := (J ⊕ P') × (C ⊕ Kv))
    (w843220.v910903 (.inr i.1, i.2)) (w843220.v910903 (.inr i.1, i.2)) (w843220.v910903 (.inr i.1, i.2))
    fun u _ _ => (¬ ∃ p, ρ p = i.1) → u = 0)
  refine w322627 (w203413 h1 h2) (by simp) fun x => ?_
  simp only [w781523, w123454, Sum.map_inl, Sum.map_inr, id, and_assoc, Prod.forall]
  refine w279204 (and_congr_right' ⟨fun H => ⟨fun g p r => (H ..).trans (w600012 ..), fun g p r n =>
    (H ..).trans (w724416 ρ _ _ n)⟩, fun H g p r => ?_⟩)
  by_cases n : ∃ p₀, ρ p₀ = p
  · obtain ⟨p, rfl⟩ := n
    exact (H.1 ..).trans (w600012 ..).symm
  · exact (H.2 g p r n).trans (w724416 ρ _ _ n).symm

lemma w366161.w725239 [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] {w767388 : (v188849 T × J → Option (Fin b) → F) → Prop}
    {Ψ : (v188849 T × J → Option (Fin b) → F) → v188849 T × J → Option (v188849 T × P)} (h : w366161 Kv s w767388 Ψ)
    (ε : w730184 ↪ I × Kv) : w851932 (card P * (b + 1) + card I * s) fun x : v188849 T → J × Fin b ⊕ (J ⊕ P) × w730184 → F =>
      v777704 (w767388 (fun o => v089970 fun t => x o.1 (.inl (o.2, t))) ∧ ∀ g p v, x g (.inr (.inr p, v)) =
        v481252 (Ψ fun o => v089970 fun t => x o.1 (.inl (o.2, t))) (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  have h1 := fun i : I => w673907 (f := fun (y : (J × Fin b ⊕ (J ⊕ P) × w730184) ⊕ P × Option (Fin b) → F)
    (j : (J ⊕ P) × (Option (Fin b) ⊕ Kv)) => j.2.elim
      (fun t => j.1.elim (fun a => v089970 (fun t => y (.inl (.inl (a, t)))) t) fun p => y (.inr (p, t)))
      fun v => Function.extend ε (fun v' => y (.inl (.inr (j.1, v')))) 0 (i, v)) h (by
      rintro ⟨j, t | v⟩
      · rcases j with a | p
        exacts [t.rec (w843220.const 1) fun _ => w843220.v910903 _, w843220.v910903 _]
      · exact w046022 ε (fun v' => Sum.inl (Sum.inr (j, v'))) (i, v))
  refine w322627 (w970593 (w795572 h1) (fun x g j => v481252 (Ψ fun o => v089970 fun t => x o.1 (.inl (o.2, t)))
    (fun o => v089970 (fun t => x o.1 (.inl (o.2, t))) j.2) (g, j.1)) fun x u => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := Option (Fin b))]
  constructor
  · intro H
    have H₀ := H (Classical.arbitrary I)
    refine ⟨funext₂ fun g j => (H₀.2 g j.1).1 j.2, H₀.1, fun g p v => ?_⟩
    have := ((H (ε v).1).2 g p).2 (ε v).2
    simpa only [Prod.mk.eta, ε.injective.extend_apply] using this
  · rintro ⟨rfl, h1, h2⟩ i
    refine ⟨h1, fun g p => ⟨fun _ => rfl, fun v => ?_⟩⟩
    by_cases n : ∃ v', ε v' = (i, v)
    · obtain ⟨v', e⟩ := n
      simp only [← e, ε.injective.extend_apply, h2]
    · simp [Function.extend_apply' _ _ _ n, w422388]

lemma w961101 {J' : Type} [Fintype J'] {R : ℕ} (h : 3 * card J' ≤ R) :
    ∃ ρ : v426013 J J' ↪ J ⊕ Fin R, ∀ p s, ρ p = .inl s → p = .inl (.inl (.inl s)) := by
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (α := (J' ⊕ J') ⊕ J') (β := Fin R) (by simp; omega)
  refine ⟨(((Equiv.sumAssoc ..).sumCongr (.refl _)).trans (Equiv.sumAssoc ..)).toEmbedding.trans
    ((Function.Embedding.refl J).sumMap r), ?_⟩
  rintro (((p | p) | p) | p) s <;> simp

theorem w071833 {c₁ : ℕ} (hM : w390633 c₁) : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (v188849 T × Fin B × Fin π → Fin b → F) → v188849 T × Fin B × Fin π → v188849 T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | w733006 (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, w733006 (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → w733006 (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv],
        ∃ Θ : (v188849 T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → w654877,
        w851932 (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : v188849 T × Fin B × Fin π | w733006 (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : v188849 T × Fin B × Fin π, w733006 (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = v777704 (∀ g p v, x g (.inr (.inr p, v)) = w043798 (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c, h⟩ := v395425 hM
  refine ⟨3 * c + 6, fun T B π q b R hq hB hb hT h1 h2 hR hR' => ?_⟩
  obtain ⟨J', _, w767388, Ψ, a1, a2, a3⟩ := h T B π q b hq hB hb hT h1 h2
  obtain ⟨ρ, hρ⟩ := w961101 (J := Fin B × Fin π) (J' := J') (R := R) (Nat.le_of_mul_le_mul_left (c := q)
    (by nlinarith [Nat.zero_le ((Nat.log 2 q + 1) * B * (B * π))]) hq)
  let ψ := fun (k : v188849 T × Fin B × Fin π → Fin b → F) o =>
    (rename ρ (Ψ fun o => v089970 (k o)) o).getD (o.1, .inl o.2)
  have hψ : ∀ k : v188849 T × Fin B × Fin π → Fin b → F, (∀ o, Ψ (fun o => v089970 (k o)) o ≠ none) → ∀ o p,
      ψ k o = p ↔ rename ρ (Ψ fun o => v089970 (k o)) o = some p := fun k hk o p => by
    obtain ⟨p', e⟩ := Option.ne_none_iff_exists'.1 (hk o)
    simp [ψ, rename, e]
  refine ⟨ψ, fun k w456038 w475049 => ?_, fun Kv _ => ?_⟩
  · obtain ⟨-, i, t, key⟩ := a2 k w456038 w475049
    refine ⟨fun o o' e => i.rename ρ _ _ _ ((hψ k t _ _).1 e) ((hψ k t _ _).1 rfl), fun o g p e => ?_⟩
    obtain ⟨p', e1, e2⟩ := (v789959 ρ).1 ((hψ k t _ _).1 e)
    exact key o g p (hρ _ _ e2 ▸ e1)
  have w579066 : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  generalize (T + 1) ^ 4 = w at a3 w579066 ⊢
  have hN : 0 < B * π := lt_of_lt_of_le (by positivity) h1
  have : Nonempty (Fin B × Fin π) := Fintype.card_pos_iff.1 (by simpa using hN)
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin (card Kv / w + 1) × Fin w) (by
    simpa [mul_comm] using (Nat.lt_mul_div_succ (card Kv) (show 0 < w by omega)).le)
  refine ⟨_, v708981.mono ((a3.rename ρ).w725239 ε) ?_, fun x w456038 w475049 => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    have w747348 : (card Kv / w + 1) * w ≤ card Kv + w := by
      rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    have w583709 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
    generalize card Kv / w + 1 = n at w747348 ⊢
    generalize B * π = N, q ^ 2 = Q, card Kv = v at w747348 w583709 hR' ⊢
    calc (N + R) * (b + 1) + n * (c * Q * N * w + (N + R) * (b + 1 + w))
        ≤ Q * (2 * N) * (v + w) + n * (c * Q * N * w + Q * (2 * N) * (2 * w)) := by
          have : N + R ≤ Q * (2 * N) := le_trans (by omega) (Nat.le_mul_of_pos_left _ w583709)
          gcongr ?_ * ?_ + n * (_ + ?_ * ?_) <;> omega
      _ = Q * (2 * N) * (v + w) + (c + 4) * Q * N * (n * w) := by ring
      _ ≤ Q * (2 * N) * (v + w) + (c + 4) * Q * N * (v + w) := by gcongr
      _ = (c + 6) * Q * N * (v + w) := by ring
      _ ≤ _ := by gcongr; omega
  · obtain ⟨g, -, t, -⟩ := a2 (fun o t => x o.1 (.inl (o.2, t))) w456038 w475049
    simp only [g, true_and, v481252, w043798, hψ _ t]

end
end w357961.v810778.w877358
