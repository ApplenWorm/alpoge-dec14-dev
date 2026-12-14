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
  rcases h : Ψ o with _ | ⟨g', p⟩ <;> simp [rename, h, and_comm, eq_comm]

lemma w356089.rename (h : w356089 Ψ) : w356089 (rename ρ Ψ) := by
  rintro a b ⟨g, p'⟩ ha hb
  obtain ⟨p, hp, rfl⟩ := v789959 ρ |>.1 ha
  obtain ⟨p₂, hp₂, e⟩ := v789959 ρ |>.1 hb
  exact h a b _ hp (ρ.injective e ▸ hp₂)

variable [Fintype O] (v : O → F) (g : G)
lemma w600012 (p : P) : v481252 (rename ρ Ψ) v (g, ρ p) = v481252 Ψ v (g, p) := by
  refine w690476 fun o => ?_
  rw [v789959]
  exact ⟨fun ⟨p₂, hp, e⟩ => ρ.injective e ▸ hp, fun hp => ⟨p, hp, rfl⟩⟩
lemma w724416 {p' : P'} (h : ¬ ∃ p, ρ p = p') : v481252 (rename ρ Ψ) v (g, p') = 0 :=
  w108739 fun o e => h <| by obtain ⟨p, -, e⟩ := (v789959 ρ).1 e; exact ⟨p, e⟩
end

lemma w366161.rename [Fintype P'] [Fintype C] [Fintype Kv] {w767388 : (v188849 T × J → C → F) → Prop}
    {Ψ : (v188849 T × J → C → F) → v188849 T × J → Option (v188849 T × P)} (h : w366161 Kv s w767388 Ψ) (ρ : P ↪ P') :
    w366161 Kv (s + card P' * (card C + card Kv)) w767388 fun c => rename ρ (Ψ c) := by
  have hA := v708981.comp (f := fun (y : (J ⊕ P') × (C ⊕ Kv) → F) (i : (J ⊕ P) × (C ⊕ Kv)) => y (i.1.map id ρ, i.2)) h
    fun _ => Comp.w843220.v910903 _
  have hB : w516496 (card P' * (card C + card Kv)) fun y : (J ⊕ P') × (C ⊕ Kv) → F =>
      v777704 (∀ i : P' × (C ⊕ Kv), (¬ ∃ p, ρ p = i.1) → y (.inr i.1, i.2) = 0) :=
    have hl (i : P' × (C ⊕ Kv)) := Comp.w843220.v910903 (ι := (J ⊕ P') × (C ⊕ Kv)) (.inr i.1, i.2)
    w550935 (w624417 fun i => w722664 (hl i) (hl i) (hl i) fun a _ _ => (¬ ∃ p, ρ p = i.1) → a = 0) (by simp)
  refine w322627 (v708981.mul hA (v708981.loc hB)) le_rfl fun x => ?_
  rw [← w807731, ← w935483]
  congr 1
  simp only [Sum.map_inl, Sum.map_inr, id, and_assoc]
  refine propext (and_congr_right fun _ => ⟨fun H => ⟨fun g p r => by rw [H, w600012],
    fun g i hi => by rw [H, w724416 _ _ _ hi]⟩, fun H g p' r => ?_⟩)
  by_cases hp : ∃ p, ρ p = p'
  · obtain ⟨p, rfl⟩ := hp
    rw [H.1, w600012]
  · rw [H.2 g (p', r) hp, w724416 _ _ _ hp]

private def v879687 (ε : w730184 ↪ I × Kv) (i : I) (y : (J × Fin b ⊕ (J ⊕ P) × w730184) ⊕ P × Option (Fin b) → F) :
    (J ⊕ P) × (Option (Fin b) ⊕ Kv) → F
  | (.inl j, .inl t) => v089970 (fun k => y (.inl (.inl (j, k)))) t
  | (.inr p, .inl t) => y (.inr (p, t))
  | (a, .inr v) => Function.extend ε (fun w => y (.inl (.inr (a, w)))) 0 (i, v)

private lemma w723291 [Nonempty P] (ε : w730184 ↪ I × Kv) (i : I) (c : (J ⊕ P) × (Option (Fin b) ⊕ Kv)) :
    Comp.w843220 fun y => v879687 (J := J) ε i y c := by
  rcases c with ⟨j | p, (_ | k) | v⟩
  · exact ⟨.inr (Classical.arbitrary _), fun _ => 1, fun _ => rfl⟩
  · exact Comp.w843220.v910903 _
  · exact w046022 (ι := (J × Fin b ⊕ (J ⊕ P) × w730184) ⊕ P × Option (Fin b)) ε (fun w => .inl (.inr (.inl j, w))) (i, v)
  · exact Comp.w843220.v910903 _
  · exact Comp.w843220.v910903 _
  · exact w046022 (ι := (J × Fin b ⊕ (J ⊕ P) × w730184) ⊕ P × Option (Fin b)) ε (fun w => .inl (.inr (.inr p, w))) (i, v)

lemma w366161.w725239 [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] {w767388 : (v188849 T × J → Option (Fin b) → F) → Prop}
    {Ψ : (v188849 T × J → Option (Fin b) → F) → v188849 T × J → Option (v188849 T × P)} (h : w366161 Kv s w767388 Ψ)
    (ε : w730184 ↪ I × Kv) : w851932 (card P * (b + 1) + card I * s) fun x : v188849 T → J × Fin b ⊕ (J ⊕ P) × w730184 → F =>
      v777704 (w767388 (fun o => v089970 fun t => x o.1 (.inl (o.2, t))) ∧ ∀ g p v, x g (.inr (.inr p, v)) =
        v481252 (Ψ fun o => v089970 fun t => x o.1 (.inl (o.2, t))) (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  have w264725 := w795572 (I := I) fun i => v708981.comp (f := v879687 ε i) h (w723291 ε i)
  refine w322627 (w970593 w264725 (fun x g pt => v481252 (Ψ fun o => v089970 fun t => x o.1 (.inl (o.2, t)))
    (fun o => v089970 (fun t => x o.1 (.inl (o.2, t))) pt.2) (g, pt.1)) fun x w128421 => ?_) (by simp) fun _ => rfl
  simp only [v879687, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro H
    have i₀ : I := Classical.arbitrary I
    have hb : w128421 = _ := funext fun g => funext fun pt => by simpa [v879687] using (H i₀).2 g pt.1 (.inl pt.2)
    refine ⟨hb, (H i₀).1, fun g p v => ?_⟩
    simpa [v879687, ε.injective.extend_apply] using (H (ε v).1).2 g p (.inr (ε v).2)
  · rintro ⟨rfl, hG, hq⟩ i
    refine ⟨hG, fun g p r => ?_⟩
    rcases r with t | u
    · simp
    · by_cases hu : ∃ v, ε v = (i, u)
      · obtain ⟨v, w573381⟩ := hu
        simpa [v879687, ← w573381, ε.injective.extend_apply] using hq g p v
      · simp [Function.extend_apply' _ _ _ hu, w043798]

lemma w961101 {J' : Type} [Fintype J'] {R : ℕ} (h : 3 * card J' ≤ R) :
    ∃ ρ : v426013 J J' ↪ J ⊕ Fin R, ∀ p s, ρ p = .inl s → p = .inl (.inl (.inl s)) := by
  have e : (J' ⊕ J') ⊕ J' ↪ Fin R :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simp [Fintype.card_sum]; omega))
  refine ⟨(((Equiv.sumAssoc J J' J').sumCongr (Equiv.refl J')).trans (Equiv.sumAssoc _ _ _)).toEmbedding.trans
    (Function.Embedding.sumMap (Function.Embedding.refl J) e), fun p s hp => ?_⟩
  rcases p with ((j | a) | a) | a <;> simp_all [Function.Embedding.sumMap]

private lemma w407153 {O P : Type} [Fintype O] {φ : O → Option P} (h : ∀ o, φ o ≠ none) (d : P) (v : O → F)
    (p : P) : v481252 φ v p = w043798 (fun _ => 1) (fun o => (φ o).getD d) v p := by
  refine Finset.sum_congr rfl fun o _ => ?_
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (h o)
  simp [ha]

private lemma v022012 {c q N R b v w : ℕ} (hR : R ≤ N) (hbw : b + 1 ≤ w) (hq : 1 ≤ q ^ 2) (w653346 : v / w * w ≤ v) :
    (N + R) * (b + 1) + (v / w + 1) * (c * q ^ 2 * N * w + (N + R) * (b + 1 + w)) ≤
      (3 * c + 6) * q ^ 2 * N * (v + w) :=
  calc (N + R) * (b + 1) + (v / w + 1) * (c * q ^ 2 * N * w + (N + R) * (b + 1 + w))
      ≤ 2 * N * w + (v / w + 1) * (c * q ^ 2 * N * w + 2 * N * (2 * w)) := by gcongr <;> omega
    _ = 2 * N * w + (v / w * w + w) * (N * (c * q ^ 2 + 4)) := by ring
    _ ≤ 2 * N * (v + w) + (v + w) * (N * (c * q ^ 2 + 4)) := by gcongr; omega
    _ = (v + w) * N * (c * q ^ 2 + 6) := by ring
    _ ≤ (v + w) * N * ((3 * c + 6) * q ^ 2) := by gcongr; nlinarith
    _ = (3 * c + 6) * q ^ 2 * N * (v + w) := by ring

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
  obtain ⟨c, hc⟩ := v395425 hM
  refine ⟨3 * c + 6, fun T B π q b R hq hB w287275 w108647 h5 w911673 h7 w376869 => ?_⟩
  obtain ⟨J', _, w767388, Ψ, hJ', hk, hG⟩ := hc T B π q b hq hB w287275 w108647 h5 w911673
  have hπ : 0 < π := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at h5; omega
  have w870891 : 3 * card J' ≤ R := by
    refine Nat.le_of_mul_le_mul_left ?_ hq
    calc q * (3 * card J') ≤ 3 * (c * (Nat.log 2 q + 1) * B * (B * π)) := by linarith
      _ = 3 * c * (Nat.log 2 q + 1) * B * (B * π) := by ring
      _ ≤ (3 * c + 6) * (Nat.log 2 q + 1) * B * (B * π) := by gcongr; omega
      _ ≤ q * R := h7
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    have : 0 < (3 * c + 6) * (Nat.log 2 q + 1) * B * (B * π) := by positivity
    rw [Nat.mul_zero] at h7
    omega
  obtain ⟨ρ, hρ⟩ := w961101 (J := Fin B × Fin π) w870891
  let d : v188849 T × (Fin B × Fin π ⊕ Fin R) := (0, .inr ⟨0, hR⟩)
  let ψ : (v188849 T × Fin B × Fin π → Fin b → F) → v188849 T × Fin B × Fin π → v188849 T × (Fin B × Fin π ⊕ Fin R) :=
    fun k o => (rename ρ (Ψ fun o => v089970 (k o)) o).getD d
  have hsome : ∀ k : v188849 T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | w733006 (k o) = γ} ≤ (π + 1) * 2 ^ T) →
      (∀ o, w733006 (k o) < B) → ∀ o, rename ρ (Ψ fun o => v089970 (k o)) o = some (ψ k o) := by
    intro k h1 h2 o
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((hk k h1 h2).2.2.1 o)
    simp [ψ, rename, ha]
  refine ⟨ψ, fun k h1 h2 => ⟨fun a a' e => ?_, fun o g p e => ?_⟩, fun Kv _ => ?_⟩
  · exact (hk k h1 h2).2.1.rename ρ a a' _ (hsome k h1 h2 a) (by rw [e]; exact hsome k h1 h2 a')
  · obtain ⟨p₀, h₀, h₀'⟩ := (v789959 ρ).1 (e ▸ hsome k h1 h2 o)
    obtain rfl := hρ p₀ p h₀'
    exact (hk k h1 h2).2.2.2 o g p h₀
  · have hw : 0 < (T + 1) ^ 4 := by positivity
    have hle : card Kv ≤ (card Kv / (T + 1) ^ 4 + 1) * (T + 1) ^ 4 := by
      have := Nat.div_add_mod (card Kv) ((T + 1) ^ 4)
      have := Nat.mod_lt (card Kv) hw
      nlinarith
    let ε : Kv ↪ Fin (card Kv / (T + 1) ^ 4 + 1) × Fin ((T + 1) ^ 4) :=
      (Fintype.equivFin Kv).toEmbedding.trans ((Fin.castLEEmb hle).trans finProdFinEquiv.symm.toEmbedding)
    have : NeZero B := ⟨hB.ne'⟩
    have : NeZero π := ⟨hπ.ne'⟩
    refine ⟨_, v708981.mono ((hG.rename ρ).w725239 ε) ?_, fun x h1 h2 => ?_⟩
    · have hbw : b + 1 ≤ (T + 1) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (T + 1))
      have w653346 := Nat.div_mul_le_self (card Kv) ((T + 1) ^ 4)
      have w423175 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      exact v022012 w376869 hbw w423175 w653346
    · have hk' := hk (fun o t => x o.1 (.inl (o.2, t))) h1 h2
      have w495259 : ∀ (u : v188849 T × Fin B × Fin π → F) gp, v481252 (rename ρ (Ψ fun o => v089970 fun t => x o.1 (.inl (o.2, t)))) u gp
          = w043798 (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t))) u gp := fun u gp =>
        w407153 (fun o => by rw [hsome _ h1 h2 o]; simp) d u gp
      simp only [w495259]
      exact congrArg v777704 (propext (and_iff_right hk'.1))

end
end w357961.v810778.w877358
