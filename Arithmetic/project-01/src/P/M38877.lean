import P.M23898
import P.M83381
import P.M15881

namespace w595962

open w242173.K Matrix Module NumberField IntermediateField w807688 w217432.w711555 w823596.w686899
open private v431334.w923518 w957564.w923518 w705118.w027430 from P.M29564

def w532539 : Prop := ∀ [Primcodable w340002], w196296 →
  ∃ R : ℕ × (w340002 × w340002) × ℕ → List w965667, Computable R ∧ ∀ (E b : ℕ) (α : w340002) [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯),
    (∀ x ∈ R (E, (α, (δ : ℚ⟮α⟯)), b), ∃ A : w589644 ℚ⟮α⟯, w085875 b (δ : ℚ⟮α⟯) A ∧ w807485 x A) ∧
      ∀ M C, w528229 M C → (∀ g, w586307 g ∣ M g) → w863521 M C b ≤ E → finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
        ∀ A : w589644 ℚ⟮α⟯, w085875 b (δ : ℚ⟮α⟯) A → ∃ x ∈ R (E, (α, (δ : ℚ⟮α⟯)), b), w807485 x A

theorem w774113 {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) :
    ∃ t, w687449 j E t := by
  obtain ⟨s, hs⟩ : (w731685 j).toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  refine ⟨s.sup fun T => (v553761 E T).toNat, fun T hT => ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  refine AddSubgroup.closure_mono (h := s) (fun S hS => ?_) ?_
  · exact ⟨hs.le (Submodule.subset_span hS), (Int.self_le_toNat _).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun T => (v553761 E T).toNat) hS))⟩
  · rw [← Submodule.span_int_eq_addSubgroupClosure, hs]
    exact hT

theorem w888338 {K : w870640} [NumberField K] (A : w589644 K) : w702416 A := fun e g F => by
  obtain rfl := F.dim_eq
  obtain ⟨n, good⟩ := (w143598 K A).1
  obtain ⟨Ω, fac, -⟩ := w821443 (finrank ℚ K + dim A) (n + finrank ℚ K + (discr K).natAbs) K A _ _ _ _
    le_self_add le_add_self ⟨by omega, le_add_self⟩ (fun w E l => good w E (by omega)) F.w930496
  obtain ⟨j, w443008, pr⟩ := w974556 fac.1
  obtain ⟨t, span⟩ := w774113 j (-J _ ℤ)
  replace span := span.mono (le_self_add (b := Fintype.card (Fin (8 * dim A) ⊕ Fin (8 * dim A))))
  obtain ⟨H, -, f⟩ := v259879
  obtain ⟨I, -, i⟩ := w814164 w447356
  obtain ⟨χ, hχ⟩ := (w700985 K).1
  obtain ⟨d, d₀, dual⟩ : ∃ d, 0 < d ∧ w071226 F.complex d := ⟨_, Nat.factorial_pos _,
    w957564.w923518 fac F.w154870 F.kernel w443008 (v431334.w923518 pr le_add_self span)⟩
  obtain ⟨k, k₀, E, hE⟩ : ∃ k, 0 < k ∧ ∃ E, w223412 F.complex E k := ⟨_, by positivity,
    w705118.w027430 (fac.w306530 w443008 (Nat.factorial_ne_zero _)
      (f _ j _ _ le_add_self pr span)) (Nat.factorial_ne_zero _) F.w154870 F.kernel⟩
  obtain ⟨E', w745764, inv⟩ := i _ _ F.complex F.law χ E (d + k + Fintype.card (v589840 (dim A))) le_add_self
    (dual.v873494 (Nat.dvd_factorial d₀ (by omega))) (hE.v873494 (Nat.dvd_factorial k₀ (by omega)))
    (w800117 K A e _ F χ hχ E _ hE) fun s a ha => (w842965 K A A e _ F F a ha).1 s
  exact ⟨_, F.w575774 hχ w745764 (Nat.factorial_ne_zero _) inv⟩

theorem w411605.w807725 {β : ℕ → ℕ} (hβ : ∀ n, β n ≤ n) (s : w411605 β) :
    ∃ H : ℕ × ℕ → ℕ, Computable H ∧
    ∀ (K : w870640) [NumberField K] n N (A : w589644 K), 2 ≤ n → n ≤ N → finrank ℚ K ≤ min (β N) n → (discr K).natAbs ≤ n →
      w205631 (β N) n A → ∃ k m, ∃ c : w838412 (dim A) k m,
        9 ∣ k ∧ c.v225906 K n ∧ c.v721114 (H (n, N)) ∧ c.w012522 A := by
  obtain ⟨k, hk, w042391, covers⟩ := (w741503 w700985 (w779669 hβ w842965 w800117
    (w162011 hβ s) (w814164 w447356))).v084641 6
  obtain ⟨B, hB, w569673⟩ := w783149 hβ (w555409 hβ w283376 w952398 s)
  obtain ⟨r, hr, e₁⟩ : ∃ r : ℕ → ℕ, Computable r ∧ ∀ N, w100696 N (16 * (k N).factorial) = r N :=
    ⟨_, by unfold w100696; fun_prop, fun _ => rfl⟩
  obtain ⟨l, hl, e₂⟩ : ∃ l : ℕ → ℕ, Computable l ∧ ∀ N, w660788 N (k N).factorial = l N :=
    ⟨_, by simp only [w660788, e₁]; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, e₃⟩ : ∃ b : ℕ → ℕ, Computable b ∧ ∀ N, B N (l N) = b N := ⟨_, hB.comp .id hl, fun _ => rfl⟩
  obtain ⟨t, ht, e₄⟩ : ∃ t : ℕ → ℕ, Computable t ∧ ∀ N, w764789 (b N) (b N) = t N :=
    ⟨_, by unfold w764789; fun_prop, fun _ => rfl⟩
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ × ℕ → ℕ, Computable D ∧ ∀ x : ℕ × ℕ, w419404 x.2 x.1 (k x.2).factorial (b x.2) +
      x.1 * b x.2 * (2 * w660788 x.2 (k x.2).factorial ^ 2) + b x.2 = D x := by
    refine ⟨_, ?_, fun _ => rfl⟩
    simp only [w419404, e₁, e₂, e₄]
    unfold w764789
    fun_prop
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ × ℕ → ℕ, Computable H ∧ ∀ x, 3 ^ (D x * D x) = H x := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun x => (H x * H x) ^ H x * 2 ^ H x * H x ^ H x + H x + ((k x.2).factorial + D x + D x), by fun_prop,
    fun K _ n N A hn le hd w739387 ⟨d₂, good⟩ => ?_⟩
  obtain ⟨d₁, d₃⟩ := le_min_iff.1 hd
  have hK := And.intro (d₃.trans le) (w739387.trans le)
  have w603302 := fun w E (o : N < v200799.p E) => good w E (le.trans_lt o)
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : w340002 →+* ℂ := (IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((w700985 K).2 A e).1
  obtain ⟨X, cover⟩ := covers N K A e _ F d₁ d₂ hK w603302
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := w569673 N (w660788 N (k N).factorial) K A e _ F d₁ d₂ hK w603302 _
    (w660788 (dim A) (k N).factorial) X (by unfold w660788 w100696; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (w860312 (by omega) (d₂.trans (hβ N)))))
    ((dvd_mul_right _ _).mul_right _) cover
  rw [e₂, e₃] at h low
  obtain ⟨m, C, p, q, u, -⟩ := w595962.w336885 w700985 w842965 w719430 w348252 cover
    (d₂.trans (hβ N)) hn d₃ ((w788670 K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
      (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans w739387)) ⟨le_rfl, good⟩ c₀ h low (eq (n, N))
        (eq' (n, N))
  exact ⟨_, m, C, .trans (by decide) (Nat.factorial_dvd_factorial (w042391 N)), p, q, u⟩

theorem w988441 {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Computable n)
    (hf : Computable₂ f) : Computable fun a => ∑ i ∈ Finset.range (n a), f a i :=
  (w980339 (map (v377363 hn) hf)).of_eq fun a => by
    induction n a <;> simp [List.range_succ, Finset.sum_range_succ, *]

theorem w475071 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (hM : Computable M) (hC : Computable₂ C) :
    Computable (w863521 M C) := by
  have p : Computable w401342 := by
    unfold w401342
    fun_prop
  have n : Computable fun b : ℕ => 32 * b + 1 := by fun_prop
  have d : Computable w814108.w032286 := by
    unfold w814108.w032286
    fun_prop
  have D := d.comp (add p (w988441 n (hM.comp .snd).to₂))
  have q : Computable fun x : ℕ × ℕ => M x.2 ^ x.2 := pow (hM.comp .snd) .snd
  exact add D (w988441 n (add (mul (mul q q) (mul q q))
    (w988441 (add (D.comp .fst) (.const 1)) (hC.comp (snd .fst) .snd).to₂)).to₂)

theorem w322623 : w532539 := by
  intro _ field
  obtain ⟨β, hβ, s, w865349⟩ := w841282
  obtain ⟨H, hH, complete⟩ := s.w807725 hβ
  obtain ⟨R, hR, search⟩ := w621248 (fun f => w489642 f) field
  obtain ⟨N, hN, level⟩ := w247468 field
  have π : Computable fun x : (ℕ × (w340002 × w340002) × ℕ) × ℕ => x.1.2 := snd .fst
  refine ⟨_, v587365.w474244 (v377363 (add (snd .snd) (.const 1))) (hR.comp (((v206528 π).pair (hN.comp π)).pair
    (Computable.snd.pair (hH.comp ((hN.comp π).pair (add (hN.comp π) (v206528 .fst))))))), fun E b α _ x => ?_⟩
  obtain ⟨h₂, h₃, w739387, w641148⟩ := level α (x : ℚ⟮α⟯) b
  have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : w340002) = 2 * ((x : ℚ⟮α⟯) : w340002) := rfl
  have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : w340002) = 3 * ((x : ℚ⟮α⟯) : w340002) := rfl
  refine ⟨fun y hy => ?_, fun M C θ d p deg o A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨k, m, c, nine, valid, test, test', w634773⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, w561058, -⟩ := valid.w539331
    rw [← two] at test
    rw [← three] at test'
    exact ⟨A, ⟨dim.trans_le (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), (w253231 x).2
      ⟨(valid.w921658 w561058 x).1 test,
        (valid.w644295 nine (fun B _ _ => w888338 B) w561058 x).1 test'⟩⟩, w634773 A w561058⟩
  · have hb := w865349 M C θ d b _ (le_add_right h₃) (le_add_left p)
    obtain ⟨p, q⟩ := (w253231 x).1 good.2
    obtain ⟨k, m, c, nine, valid, small, w561058⟩ := complete _ _ _ A h₂ le_self_add
      (le_min (deg.trans hb) (deg.trans h₃)) w739387 ⟨good.1.trans hb, fun w E l => p w E
        (le_antisymm (w265827 (E.e.comp (algebraMap ℚ⟮α⟯ w340002)) (2 * x)) (two ▸ w641148 _ E.e (by simpa using o) l))⟩
    have test := (valid.w921658 w561058 x).2 p
    have test' := (valid.w644295 nine (fun B _ _ => w888338 B) w561058 x).2 q
    rw [two] at test
    rw [three] at test'
    obtain ⟨y, hy, w634773⟩ := (search α _ _ _ _).2 k m c nine valid test test' small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, w634773 A w561058⟩

end w595962
