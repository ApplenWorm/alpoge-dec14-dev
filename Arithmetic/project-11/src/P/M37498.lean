import P.M91749

section

noncomputable section
namespace w403962.w820376.w552837
open w439130 MvPolynomial w357961 w357961.w560388.w846893 w439130.V w820376.w057328 w439130.V.w618655
  w413887
open w357961.w080701 (w702044)

theorem w342949 {S : Type} [CommRing S] {U Λ : Sˣ} {P P' X π β : S} {a a' : ℤ} {l θ N : ℕ}
    (hP : IsUnit P)
    (h₁ : P * (U ^ a : Sˣ) * π = P' * (U ^ a' : Sˣ))
    (h₂ : P ^ l * β = X * P' ^ l * (U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) : Sˣ)) :
        β * Λ ^ θ * U ^ N = X * π ^ l := by
  refine (((hP.mul (U ^ a).isUnit).pow l).mul_right_inj).1 ?_
  have e : U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) * ((U ^ a) ^ l * U ^ N * Λ ^ θ) =
      (U ^ a') ^ l := by
    rw [zpow_neg, zpow_natCast, mul_mul_mul_comm, inv_mul_cancel, mul_one, ← zpow_natCast,
      ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
    congr 1
    ring
  generalize U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) = Z at h₂ e
  have e' := congrArg Units.val e
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at e'
  rw [mul_left_comm _ X, ← mul_pow, h₁, mul_pow, mul_pow, ← e']
  linear_combination (((U ^ a : Sˣ) : S) ^ l * U ^ N * Λ ^ θ) * h₂

theorem w624528 : w133384 := by
  classical
  intro hS _ w570170 w285604 hT σ γ Φ ψ _ _ s r r' K δ l y l' 𝓛 𝓜 𝒩 j I D W hr hK hy hl w604799 p _ hp c hc
      Ω _ _ T Θ v w167635 hinj
  have w205606 : Fintype.card (σ ⊕ Fin r) ≤ K := by
    rwa [Fintype.card_sum, ← Fintype.card_congr 𝒩.ε, Fintype.card_fin, Fintype.card_fin]
  have two : 0 < 2 ^ l := by positivity
  have w260169 : K * D ≤ W := Nat.mul_le_mul_right D (Nat.le_mul_of_pos_right K two)
  have K1 : 1 ≤ K := by omega
  have D2 : 2 ≤ D := by omega
  have w560959 : D ≤ W := (Nat.le_mul_of_pos_left D K1).trans w260169
  have w077334 : W ≤ K * W := Nat.le_mul_of_pos_left W K1
  have w065988 : Fintype.card (σ ⊕ Fin r) * (D + 1) ≤ 2 * W :=
      (Nat.mul_le_mul w205606 (by omega : D + 1 ≤ 2 * D)).trans (by linarith)
  let φ := WittVector.map (p := p) (algebraMap (w702044 p) Ω)
  let cc := WittVector.constantCoeff (p := p) (R := Ω)
  have name : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (v : Φ → S) (o : Option Φ),
      f (o.elim 0 v) = o.elim 0 (f ∘ v) := fun f v o => o.rec (map_zero f) fun _ => rfl
  obtain ⟨⟨-, a₂, a₃, -, a₅, -⟩, ⟨-, -, -, a₇, -⟩, a₈⟩ := w604799 _ _ T Θ v (w843271 φ hc) w167635
  obtain ⟨⟨b₁, -, b₃, b₄, w758661, b₆⟩, ⟨-, -, w993495, -, b₈, w657702⟩, -⟩ :=
    w604799 _ _ _ _ _ (w843271 cc (w843271 φ hc)) (w895456 cc w167635)
  simp only [w636955.map, ← name cc] at a₂ a₃ a₅ a₇ b₁ b₃ b₄ w758661 b₆ w993495 b₈ w657702
  set x : w300491 p (σ ⊕ Fin r) Ω := fun l => (𝒩.name.x l).elim 0 v
  have w574703 : ∀ P, w759676.w092630 p (w702044 p) x (w408800.v126221.subst (c ∘ j) P) =
      w002467 (φ ∘ c ∘ j) x P := w885139 φ _ x
  obtain ⟨Q, hQ⟩ := w570170 p (w702044 p) σ (Fin r)
      (fun i => w408800.v126221.subst (c ∘ j) (𝓛.ρ i)) K δ l y
      (by simpa using hr) w205606
    (fun i => by
      have := (a₃ i).2
      rwa [Function.comp_assoc, ← v532875, totalDegree, support_map_of_injective _
        (WittVector.map_injective _ (algebraMap (w702044 p) Ω).injective)] at this)
    ((mul_comm _ _).trans_le ((Nat.mul_le_mul (Nat.le_mul_of_pos_left _ K1) D2).trans hp.le)) hy
  rw [Fintype.card_fin, ← hl] at hQ
  let P : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
      Sum.elim (fun i => rename (Sum.map id .inl) (𝓛.R i)) 𝓛.ρ
  have mem : ∀ i, Sum.inl i ∉ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) →
      i ∉ Finset.univ.map 𝓛.e := fun i h h' => h (by simpa using h')
  have w951026 := w285604 p (2 ^ l) (w702044 p) Ω _ _ (Finset.univ.map (𝓛.e.trans Function.Embedding.inl))
    (fun i => w408800.v126221.subst (c ∘ j) (P i)) x
        (fun l k => (x l).coeff 0 * cc ((𝒩.name.A l k).elim 0 v))
    (by
      rintro (i | i) hi k _ <;> rw [w574703] <;> refine congrArg (WittVector.coeff · k) ?_
      exacts [(w208855 _ _ _).trans (a₅ i (mem i hi)), (a₃ i).1])
    (by
      have e : ∀ P, aeval
          (fun l => (x l).coeff 0) (w408800.v126221.subst
              (WittVector.constantCoeff ∘ c ∘ j) P) =
          w002467 ((cc ∘ φ ∘ c) ∘ j) (fun l => cc (x l)) P := w885139 _ _ _
      simp only [w991101, v532875, w021125, e]
      refine ⟨?_, fun w h₀ h => w454819 b₄
        (congrFun (Matrix.eq_zero_of_mulVec_eq_zero b₆.ne_zero (v := fun i => w (.inl i))
            (funext fun i => ?_))) fun i => ?_⟩
      · rintro (i | i) hi
        exacts [(w208855 _ _ _).trans (w758661 i (mem i hi)), (b₃ i).1]
      · by_cases hi : i ∈ Finset.univ.map 𝓛.e
        · simpa [Matrix.mulVec, dotProduct, -Finset.mem_map, hi] using h₀ (.inl i)
              (by simpa using hi)
        · have := h (.inl i) (by simpa using hi)
          simp only [mul_comm (w _)] at this
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, if_neg hi]
          exact (w547909 _ _ _ _).symm.trans this
      · exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (h (.inr i) (by simp)))
    (by
      have ex : ∀ l : Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))), ∃ i,
          .inl (𝓛.e i) = l.1 :=
        fun l => let ⟨i, _, h⟩ := Finset.mem_map.1 l.2; ⟨i, h⟩
      choose g hg using ex
      let G : (v973332 fun _ : Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) =>
        2 ^ l + 1) → v973332 fun _ : Fin 𝓛.s => 2 ^ l + 1 := fun w => ⟨(g w.1.1, w.1.2), w.2⟩
      have inj : Function.Injective G := fun w w' h => Subtype.ext (Prod.ext
        (Subtype.ext ((hg _).symm.trans ((congrArg (fun t => Sum.inl (𝓛.e t.1.1)) h).trans (hg _))))
            (congrArg (·.1.2) h))
      intro A A' h
      refine rename_injective G inj (hinj ?_)
      have e : (fun w => (T w.1.1).coeff w.1.2) ∘ G = fun w => (x w.1.1).coeff w.1.2 :=
        funext fun w => congrArg (·.coeff w.1.2) ((a₂ _).symm.trans (congrArg x (hg _)))
      rw [ev, aeval_rename, aeval_rename, e]
      exact h)
    (by
      simp only [w021125, w574703]
      rintro (i | i) hi k
      · exact (Finset.sum_congr rfl fun l _ => congrArg (· * _) (w377777 cc _ _ _)).trans
          ((w547909 _ _ _ _).trans (b₈ k i (mem i hi)))
      · exact (Finset.sum_congr rfl fun l _ => congrArg (· * _) (w377777 cc _ _ _)).trans
            (w993495 k i))
  obtain ⟨Q', w863907, w745140, hR⟩ := hT p (2 ^ l) (w702044 p) Ω σ _ r' r D W l' _ Q x
      (fun l k => cc ((𝒩.name.A l k).elim 0 v))
    (fun q => (𝒩.name.ν q.1 q.2).elim 0 v) hQ (fun i => (w574703 _).trans (a₃ i).1)
    (by
      refine ne_of_eq_of_ne ?_ b₄.ne_zero
      exact (eval₂_comp_left cc φ x _).trans
          ((w355055 _ _ _ _).trans (w355055 (RingHom.id Ω) _ _ _).symm))
    (fun l => (b₁ l).ne_zero) w951026
    (fun i a => by
      simp only [w021125, w574703, mul_assoc]
      exact (map_sum cc _ _).symm.trans ((congrArg cc (a₇ a i)).trans (map_zero cc)))
    (w079297 w657702)
  obtain ⟨-, -, -, gen, -, -, -, sub⟩ := hS p (w702044 p) (2 ^ l + 1) Φ Ω v
  have ins : ∀ o : Option Φ, w494645.w685856 p (w702044 p) (2 ^ l + 1) v (1 : ℕ) (o.elim 0 v) :=
      fun o =>
    o.rec (fun _ _ => by simp) fun a => by simpa using gen a
  obtain ⟨Q₀, w992839, e₁⟩ := sub _ (Sum.elim x fun q => (𝒩.name.ν q.1 q.2).elim 0 v) 1 _
    (fun i => i.rec (fun _ => ins _) fun _ => ins _) ⟨Q', w863907, rfl⟩
  change ev _ _ v Q₀ = ev _ _ _ Q' at e₁
  refine ⟨Q₀, w606670.2 fun a ha => (w606670.1 w992839 a ha).trans ?_, e₁ ▸ w745140, fun f => ?_⟩
  · rw [Nat.cast_one, one_mul]
    exact Nat.cast_le.2 (by linarith)
  obtain ⟨L₁, L₂, L₃⟩ := (a₈ f).1.1
  generalize hκ : 𝒩.w667821 f = κ at L₁ L₂ L₃
  have e0 : ¬ (p : ℤ) ∣ if κ.kind = 1 then κ.e κ.i₀ else 1 := fun h => by
    split_ifs at h with hk
    · exact L₃ hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h ((L₁ _).trans_lt hp))
    · exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h))
  obtain ⟨R, w400033, w365541⟩ := hR κ.e (if κ.kind = 2 then 1 else 0) (κ.v798554 D W) _ (by
    rcases (by omega : κ.kind = 0 ∨ κ.kind = 1 ∨ κ.kind = 2) with h | h | h <;> rw [w289150.v798554, h]
    exacts [.inl ⟨L₂ h, rfl, rfl⟩, .inr (.inl ⟨⟨κ.i₀, by rwa [if_pos h] at e0⟩, rfl, rfl⟩),
        .inr (.inr ⟨rfl, rfl⟩)]) e0
  obtain ⟨R', w733221, hR'⟩ := w768716 hS
    (Sum.elim 1 fun o : Option (Fin r) => o.elim 1 fun _ => if κ.real then 2 ^ (s + r) else 1) w400033
  refine ⟨R', w606670.2 fun a ha => (w606670.1 w733221 a ha).trans (Nat.cast_le.2 ?_),
      fun Ω' _ _ _ _ u => ?_⟩
  · have := (Finset.sum_le_card_nsmul _ _ W fun l _ => L₁ l).trans (Nat.mul_le_mul_right W w205606)
    linarith
  clear w951026 hR hQ gen sub ins a₂ a₃ a₅ a₇ a₈ b₁ b₃ b₄ w758661 b₆ w993495 b₈ w657702 mem w574703 hinj hy hl
      w570170 w285604 hT
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap (w702044 p) Ω').injective p
  let χ := WittVector.map (p := p) (algebraMap Ω Ω')
  let cc' := WittVector.constantCoeff (p := p) (R := Ω')
  have sat := w843271 χ (w843271 φ hc)
  obtain ⟨⟨c₁, -⟩, -, c₂⟩ := w604799 _ _ _ _ _ sat (w895456 χ w167635)
  obtain ⟨⟨d₁, -, -, d₂, -⟩, ⟨-, d₃, w451989, w742736, -, w154343⟩, w800839⟩ :=
    w604799 _ _ _ _ _ (w843271 cc' sat) (w895456 cc' (w895456 χ w167635))
  obtain ⟨reg, hβ, hE⟩ := c₂ f
  obtain ⟨w145547, -, w636585⟩ := w800839 f
  rw [hκ] at reg hβ hE w145547 w636585
  replace hβ := hβ.spec u
  replace hE := fun i => (hE i).spec u
  have ad := v257502 κ _ w145547 _ _ _ (e₀ := ((if κ.kind = 1 then κ.e κ.i₀ else 1 : ℤ) : Ω'))
      (by split_ifs <;> simp)
    (fun h => e0 ((CharP.intCast_eq_zero_iff Ω' p _).1 h))
    (fun i => (w636585 i).spec fun j => Units.map (cc' : _ →* Ω') (u j)) fun a => by
      generalize (𝒩.name.map fun o => o.elim 0 (cc' ∘ χ ∘ v)) = z at d₁ d₂ d₃ w451989 w742736 w154343
      obtain ⟨b, b', h⟩ := w079297 w154343 fun i => z.V (.inl i) a
      refine ⟨b, b', fun l => sub_eq_zero.1 ((mul_eq_zero.1 (congrFun (w454819 d₂
        (w := fun l => z.x l * (z.V l a - (∑ k, z.A l k * b k + ∑ a, z.ν l a * b' a)))
        (fun i => by rw [← h, sub_self, mul_zero]) fun i => ?_) l)).resolve_left (d₁ l).ne_zero)⟩
      simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← mul_assoc _ _ (b _), ← mul_assoc _ _ (b' _)]
      rw [Finset.sum_comm (γ := σ ⊕ Fin r), Finset.sum_comm (γ := σ ⊕ Fin r)]
      simp only [← Finset.sum_mul, d₃ _ i, w451989 _ i, w742736 _ i, zero_mul, Finset.sum_const_zero,
          add_zero, sub_zero]
  simp only [← w328053 cc', w636955.map, ← name cc', ← name χ] at ad
  have hx : w300491.map (algebraMap Ω Ω') x = (𝒩.name.map fun o => o.elim 0 (χ ∘ v)).x :=
      funext fun l => name χ v _
  generalize (𝒩.name.map fun o => o.elim 0 (χ ∘ v)) = z at c₁ reg hβ hE hx
  obtain ⟨E, w745764⟩ : ∃ E, E = 𝒩.classes.v493246 (χ ∘ v) u f := ⟨_, rfl⟩
  have w005286 : ∀ i, (𝒩.classes.z f i).elim 0 (w864373 (χ ∘ v) u) = E i := fun i => by rw [w745764]; rfl
  simp only [w005286] at hE ad
  have h₁ : E (.inl (.inl (.inl none))) = u (false, κ.real) := by
    simpa [w289150.v493246] using hE (.inl (.inl (.inl none)))
  have h₂ := fun l => hE (.inl (.inl (.inl (some l))))
  have h₃ := fun l => hE (.inl (.inl (.inr l)))
  have h₄ : E (.inr none) = u (true, κ.real) := by simpa [w289150.v493246] using hE (.inr none)
  have h₅ := fun j => hE (.inr (some j))
  simp only [w289150.v493246, w289150.w464261, one_mul, zpow_zero, mul_one] at h₂ h₃ h₅ hβ
  generalize u (false, κ.real) = U at h₁ h₂ h₃ h₅ hβ hE ad
  generalize u (true, κ.real) = Λ at h₄ hβ hE
  clear d₁ d₂ d₃ w451989 w742736 w154343 w800839 c₂ w145547 w636585 w604799 hS name w005286 sat w863907 w992839 w400033 w733221 two w260169 K1 D2
      w560959 w077334 w065988 w205606 hK hr
  clear w745140 e0 L₁ L₂ L₃ w167635 hc hp hκ P Q
  let π : Option (Fin r) → WittVector p Ω' :=
      fun o => o.elim 1 (fun _ => if κ.real then 2 ^ (s + r) else 1) * E (.inr o)
  have w274198 : ∀ j : Fin r, κ.v408170 z (j.natAdd s).castSucc * (U ^ κ.w049674 (s + j) : _ˣ) * π
      (some j) = κ.v408170 z (j.natAdd s).succ * (U ^ κ.w049674 (s + j + 1) : _ˣ) := fun j => by
    rw [← sub_add_cancel (κ.w049674 (s + j + 1)) (κ.w049674 (s + j)), zpow_add, Units.val_mul,
      ← mul_assoc (κ.v408170 z (j.natAdd s).succ), ← h₅]
    simp only [π, Option.elim]
    ring
  rw [e₁, w057328.w011551, hR', w365541 Ω' (fun l => E (.inl (.inl (.inl (some l)))))
    (fun l => E (.inl (.inl (.inr l)))) U (𝒩.classes.w464261 (χ ∘ v) u f)
        (fun q => E (.inl (.inr q))) π (U.isUnit.map cc').ne_zero ?_ ?_ ?_ ?_ ?_ ?_]
  · refine congrArg (_ * ev _ _ · R) (funext ?_)
    rintro ((((_ | l) | l) | q) | (_ | j)) <;> simp [← h₁, w745764, π, apply_ite Int.cast] <;> rfl
  · rintro (_ | j)
    · simp only [π, h₄, Option.elim, one_mul]
      exact (Λ.isUnit.map cc').ne_zero
    · have := (reg.2.2 (j.natAdd s).succ).mul (U ^ κ.w049674 (s + j + 1)).isUnit
      rw [← w274198] at this
      exact ((isUnit_of_mul_isUnit_right this).map cc').ne_zero
  · intro l
    rw [h₂, ← mul_assoc, mul_comm _ (z.x l), h₃, ← Units.val_mul, ← zpow_add]
    split_ifs <;> simp
  · intro l
    rw [hx, h₂, mul_left_comm, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add]
    congr 3
    omega
  · intro hε a
    have hk : κ.kind ≠ 1 := fun h => hε (by rw [h]; rfl)
    rcases a with a | j
    · simpa [w289150.v493246] using hE (.inl (.inr (none, .inl a)))
    · simpa [w289150.v493246, hk, (reg.2.2 _).ne_zero] using hE (.inl (.inr (none, .inr j)))
  · refine (congrArg (v976633 _ _ _) (funext fun o =>
        (map_mul cc' _ _).trans (congrArg (· * _) ?_))).mpr ad
    rcases o with _ | j <;> simp only [Option.elim, apply_ite cc', map_pow, map_ofNat, map_one]
  · have := telescope (fun j : Fin (r + 1) =>
        κ.v408170 z ⟨s + j, by omega⟩ * (U ^ κ.w049674 (s + j) : _ˣ)) _ w274198
    change κ.v408170 z ⟨s, _⟩ * (U ^ κ.w049674 s : _ˣ) * _ =
        κ.v408170 z (Fin.last _) * (U ^ κ.w049674 (s + r) : _ˣ) at this
    rw [hx, show π none = Λ from (one_mul _).trans h₄]
    exact w342949 (reg.2.2 _) this hβ

end w403962.w820376.w552837
