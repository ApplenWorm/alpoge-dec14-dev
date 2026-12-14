import P.M11758

noncomputable section

namespace w439130.w824234

open MvPolynomial V.w052580 Encodable

namespace w525255

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem w790783 {R : β → (ℕ → ℂ) → Prop} {f : α → β} {v : α × ℕ → ℕ} (hR : v750849 R)
    (hf : Computable f) (w573381 : Computable v) : v750849 fun a x => R (f a) fun i => x (v (a, i)) := by
  obtain ⟨E, hE, w120792⟩ := hR
  refine ⟨fun a => (E (f a)).map (w876644 (w401581 fun i => v (a, i))),
    w051118 (ρ := fun p : α × ℕ => w401581 (fun i => v (p.1, i)) p.2) (w067663 w573381)
      (hE.comp hf), fun a x => ?_⟩
  dsimp only
  rw [w120792]
  refine exists_congr fun y => ?_
  show v795985 _ _ ↔ v795985 _ _
  rw [w121681, w576895]

theorem w270880 {P : α → Prop} (hP : ComputablePred P) : v750849 fun a (_ : ℕ → ℂ) => P a := by
  obtain ⟨inst, hP⟩ := hP
  refine ⟨fun a => bif decide (P a) then [] else [v122109], Computable.cond hP (Computable.const _)
    (Computable.const _), fun a x => ?_⟩
  by_cases h : P a
  · simp only [h, decide_true, Bool.cond_true, true_iff]
    exact ⟨0, w316376 _⟩
  · simp only [h, decide_false, Bool.cond_false, false_iff]
    rintro ⟨y, hy⟩
    have h1 := hy v122109 (List.mem_singleton_self _)
    rw [v511997] at h1
    exact one_ne_zero h1

theorem w062549 {p : α → MvPolynomial ℕ ℤ} (hp : w557926 p) : v310521 fun a x => aeval x (p a) = 0 := by
  obtain ⟨c, hc, w144612⟩ := hp
  have key : ∀ a (x y : ℕ → ℂ), (w876644 (fun j => 2 * j) (c a)).val (w392675 x y) = aeval x (p a) := by
    intro a x y
    rw [w501525, ← w144612, w134314]
    congr 1
    funext j
    exact w610320 x y j
  have hr : Computable fun a => w876644 (fun j => 2 * j) (c a) :=
    w663882 (ρ := fun p : α × ℕ => 2 * p.2) (by fun_prop) hc
  refine ⟨⟨fun a => [w876644 (fun j => 2 * j) (c a)], w823596.w686899.v189870 (Computable.const []) hr, fun a x => ?_⟩,
    ⟨fun a => [pre 1 (w876644 (fun j => 2 * j) (c a)) ++ [(true, [])]],
      w823596.w686899.v189870 (Computable.const []) (w823596.w686899.v508423 (w776721 hr) (Computable.const _)), fun a x => ?_⟩⟩
  · show _ ↔ ∃ y, v795985 _ _
    simp only [w915682, key, exists_const]
  · show _ ↔ ∃ y, v795985 _ _
    simp only [w915682, w887634, w853736, key, w244018, w231015]
    constructor
    · intro h
      exact ⟨fun _ => (aeval x (p a))⁻¹, by simp [h]⟩
    · rintro ⟨y, hy⟩ h
      rw [h, mul_zero, zero_add] at hy
      exact absurd hy (by norm_num)

theorem w040062 {R : α → (ℕ → ℂ) → Prop} (hR : v750849 R) :
    ∀ a x (σ : ℂ →+* ℂ), R a x → R a (σ ∘ x) := by
  obtain ⟨E, -, w120792⟩ := hR
  intro a x σ h
  obtain ⟨y, hy⟩ := (w120792 a x).1 h
  refine (w120792 a _).2 ⟨σ ∘ y, fun c hc => ?_⟩
  rw [w786952, ← w806261, hy c hc, map_zero]

theorem w895248 {R : α → (ℕ → ℂ) → (ℕ → ℂ) → Prop}
    (hR : v750849 fun a z => R a (fun i => z (2 * i)) fun i => z (2 * i + 1)) :
    v750849 fun a x => ∃ y, R a x y := by
  obtain ⟨E, hE, w120792⟩ := hR
  refine ⟨fun a => (E a).map (w876644 w750732), w051118 (ρ := fun p : α × ℕ => w750732 p.2) w191533 hE,
    fun a x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw⟩ := (w120792 a (w392675 x y)).1 (by simpa only [w610320, w329752] using hy)
    refine ⟨w392675 y w, ?_⟩
    show v795985 _ _
    rw [w121681, w698762]
    exact hw
  · rintro ⟨u, hu⟩
    refine ⟨fun i => u (2 * i), ?_⟩
    have hu' : v795985 (E a) (w392675 (w392675 x fun i => u (2 * i)) fun i => u (2 * i + 1)) := by
      rw [← w698762, w874091]
      exact (w121681 _ _ _).1 hu
    simpa only [w610320, w329752] using (w120792 a _).2 ⟨_, hu'⟩

theorem w677911 {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : v750849 R) (hl : Computable l) :
    v750849 fun a x => ∀ b ∈ l a, R (a, b) x := by
  classical
  obtain ⟨E, hE, w120792⟩ := hR
  refine ⟨fun a => (l a).flatMap fun b => (E (a, b)).map (w876644 (w216103 (encode b))),
    w823596.w686899.v622743 hl (h := fun a b => (E (a, b)).map (w876644 (w216103 (encode b))))
      (w051118 (ρ := fun p : (α × β) × ℕ => w216103 (encode p.1.2) p.2)
        (w510332 (k := fun p : α × β => encode p.2) (Computable.encode.comp Computable.snd)) hE),
    fun a x => ?_⟩
  simp only [w120792]
  show (∀ b ∈ l a, ∃ y, v795985 (E (a, b)) (w392675 x y)) ↔ ∃ y, v795985 _ (w392675 x y)
  simp only [w345551, w121681, w448936]
  constructor
  · intro h
    choose! Y hY using h
    refine ⟨fun n => (decode (α := β) n.unpair.1).elim 0 fun b => Y b n.unpair.2, fun b hb => ?_⟩
    simpa [Nat.unpair_pair, encodek] using hY b hb
  · rintro ⟨y, hy⟩ b hb
    exact ⟨_, hy b hb⟩

theorem w951863 : Computable w762898 :=
  (by fun_prop : Computable fun e : ℕ => 2 * (1 + Nat.pair e 0) + 1)

theorem w778749 {γ : Type} [Primcodable γ] {t : γ → ℕ} {c : γ → v107705} (ht : Computable t)
    (hc : Computable c) : Computable fun a => pre (t a) (c a) := by
  unfold pre
  exact w823596.w686899.map hc (h := fun a m => (m.1, t a :: m.2))
    ((Computable.fst.comp Computable.snd).pair
      (w823596.w686899.v189870 (Computable.snd.comp Computable.snd) (ht.comp Computable.fst)))

theorem w338038 {E : α × β → List v107705} (hE : Computable E) :
    Computable fun p : α × β => w163779 (E p) (encode p.2) := by
  have h1 : Computable fun q : (α × β) × v107705 => w876644 (fun j => w548624 (encode q.1.2) j) q.2 :=
    w663882 (ρ := fun q : ((α × β) × v107705) × ℕ => w548624 (encode q.1.1.2) q.2)
      (w731548 (k := fun q : (α × β) × v107705 => encode q.1.2)
        (Computable.encode.comp (Computable.snd.comp Computable.fst))) Computable.snd
  have h2 : Computable fun q : (α × β) × v107705 =>
      pre (w762898 (encode q.1.2)) (w876644 (w548624 (encode q.1.2)) q.2) :=
    w778749 (w951863.comp (Computable.encode.comp (Computable.snd.comp Computable.fst))) h1
  unfold w163779
  exact w823596.w686899.map hE (h := fun p c => pre (w762898 (encode p.2)) (w876644 (w548624 (encode p.2)) c)) h2

theorem w787862 {l : α → List β} (hl : Computable l) :
    Computable fun a => w511669 ((l a).map encode) := by
  unfold w511669
  exact w823596.w686899.v508423 (w823596.w686899.map (w823596.w686899.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
      (h := fun _ e => (false, [1, w762898 e]))
      ((Computable.const false).pair (w823596.w686899.v189870 (w823596.w686899.v189870 (Computable.const [])
        (w951863.comp Computable.snd)) (Computable.const 1)))) (Computable.const _)

theorem w794765 {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : v750849 R) (hl : Computable l) :
    v750849 fun a x => ∃ b ∈ l a, R (a, b) x := by
  classical
  obtain ⟨E, hE, w120792⟩ := hR
  refine ⟨fun a => w511669 ((l a).map encode) :: (l a).flatMap fun b => w163779 (E (a, b)) (encode b),
    w823596.w686899.v189870 (w823596.w686899.v622743 hl (h := fun a b => w163779 (E (a, b)) (encode b)) (w338038 hE))
      (w787862 hl), fun a x => ?_⟩
  simp only [w120792]
  show (∃ b ∈ l a, ∃ y, v795985 (E (a, b)) (w392675 x y)) ↔ ∃ y, v795985 _ (w392675 x y)
  simp only [w860897, w317205, w345551, w315254, w231015, w866052, w170035]
  simp only [List.map_map, Function.comp_def]
  constructor
  · rintro ⟨b, hb, w253539, hy0⟩
    let Y : ℕ → ℂ := fun i => if i = 0 then (((l a).filter fun b' => decide (b' = b)).length : ℂ)⁻¹ else
      if (i - 1).unpair.1 = encode b then (if (i - 1).unpair.2 = 0 then 1 else w253539 ((i - 1).unpair.2 - 1)) else 0
    have hY : ∀ e j, Y (1 + Nat.pair e j) = if e = encode b then (if j = 0 then 1 else w253539 (j - 1)) else 0 := by
      intro e j
      simp [Y, Nat.unpair_pair]
    have hlen : (((l a).filter fun b' => decide (b' = b)).length : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (List.length_pos_of_mem (List.mem_filter.2 ⟨hb, by simp⟩)).ne'
    refine ⟨Y, ?_, fun b' hb' c hc => ?_⟩
    · simp only [hY, encode_inj, ↓reduceIte]
      rw [w178688]
      simp [Y, hlen]
    · by_cases h : b' = b
      · subst h
        have hy : (fun j => Y (1 + Nat.pair (encode b') (j + 1))) = w253539 := by
          funext j
          simp [hY]
        rw [hy, hy0 c hc, mul_zero]
      · simp [hY, h]
  · rintro ⟨y, h1, h2⟩
    have hS : ((l a).map fun b => y (1 + Nat.pair (encode b) 0)).sum ≠ 0 := by
      intro h
      rw [h, mul_zero, zero_sub] at h1
      exact neg_ne_zero.2 one_ne_zero h1
    obtain ⟨b, hb, w713276⟩ : ∃ b ∈ l a, y (1 + Nat.pair (encode b) 0) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, ne_eq, not_not] at hc
      exact hS (List.sum_eq_zero (by simpa using hc))
    exact ⟨b, hb, fun j => y (1 + Nat.pair (encode b) (j + 1)), fun c hc => (mul_eq_zero.1 (h2 b hb c hc)).resolve_left w713276⟩

theorem w679551 {R S : α → (ℕ → ℂ) → Prop} (hR : v750849 R) (hS : v750849 S) :
    v750849 fun (p : α × Bool) x => bif p.2 then R p.1 x else S p.1 x := by
  obtain ⟨E, hE, w120792⟩ := hR
  obtain ⟨F, hF, w875129⟩ := hS
  refine ⟨fun p => bif p.2 then E p.1 else F p.1,
    Computable.cond Computable.snd (hE.comp Computable.fst) (hF.comp Computable.fst), fun p x => ?_⟩
  obtain ⟨a, _ | _⟩ := p <;> simp [w120792, w875129]

theorem w214113 {R S : α → (ℕ → ℂ) → Prop} (hR : v750849 R) (hS : v750849 S) :
    v750849 fun a x => R a x ∧ S a x :=
  w650567 (w677911 (l := fun _ => [true, false]) (w679551 hR hS) (Computable.const _)) fun a x => by simp [and_comm]

theorem w784992 {R S : α → (ℕ → ℂ) → Prop} (hR : v750849 R) (hS : v750849 S) :
    v750849 fun a x => R a x ∨ S a x :=
  w650567 (w794765 (l := fun _ => [true, false]) (w679551 hR hS) (Computable.const _)) fun a x => by simp [or_comm]

end w525255

theorem w912455 : w525255 := fun _ _ =>
  { comp := fun hR hf w573381 => w525255.w790783 hR hf w573381
    pure := fun hP => w525255.w270880 hP
    zero := fun hp => w525255.w062549 hp
    and := fun hR hS => w525255.w214113 hR hS
    or := fun hR hS => w525255.w784992 hR hS
    all := fun hR hl => w525255.w677911 hR hl
    any := fun hR hl => w525255.w794765 hR hl
    ex := fun hR => w525255.w895248 hR
    map := fun hR => w525255.w040062 hR }

end w439130.w824234
