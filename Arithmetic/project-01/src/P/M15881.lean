import P.M27896
import P.M68135
import P.M96297

namespace w595962

open w807688 NumberField IntermediateField w217432.w711555

section
variable {K : w870640} [NumberField K] {g k m n : ℕ} {c : w838412 g k m} {β : ℕ → ℕ}

omit [NumberField K] in
theorem w253231 {A : w589644 K} (x : 𝓞 K) : (∀ (w : w793557 K) (E : v200799 w), ‖E.e (x : K)‖ = 1 → w966096 A w) ↔
    (∀ (w : w793557 K) (E : v200799 w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → w966096 A w) ∧
      ∀ (w : w793557 K) (E : v200799 w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 → w966096 A w := by
  simp only [v699351]
  refine ⟨fun h => ⟨fun w E o => h w E (mt (w.asIdeal.mul_mem_left 2) o),
    fun w E o => h w E (mt (w.asIdeal.mul_mem_left 3) o)⟩, fun h w E o => ?_⟩
  by_cases p : 2 * x ∈ w.asIdeal
  · exact h.2 w E fun q => o (by simpa only [show 3 * x - 2 * x = x by ring] using w.asIdeal.sub_mem q p)
  · exact h.1 w E p

theorem w838412.v225906.w888338 (covers : v665085 β) (v : c.v225906 K n) (h₂ : 2 ≤ n)
    (deg : Module.finrank ℚ K ≤ min (β n) n) (w739387 : (discr K).natAbs ≤ n) (hg : g ≤ β n) (B : w589644 K)
    (dim : dim B = g) (d : c.w012522 B) : w702416 B := by
  obtain ⟨A, good, a, a₀, ha⟩ := w828499 w719430 g k m c K n h₂ v
  obtain ⟨b, b₀, hb⟩ := d
  obtain ⟨H, -, h⟩ := covers
  exact fun e _ F => ⟨_, h n K B e _ F (deg.trans (min_le_left _ _)) ((F.dim_eq.symm.trans dim).trans_le hg)
    ⟨deg.trans (min_le_right _ _), w739387⟩ fun w E l =>
      (w297701 b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).w916235 (good.2 w E l)⟩

end

variable [Primcodable w340002]

theorem w525824 (field : w196296) {β : ℕ → ℕ} (covers : v665085 β) (complete : w154977 β) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → w929178 R b := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := w621248 (fun f => w489642 f) field
  obtain ⟨N, hN, level⟩ := w247468 field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R ((x.1, N x), g, H (N x)), w823596.w686899.v622743
    (w823596.w686899.v377363 (w823596.w686899.add .snd (.const 1))) (h := fun (x : (w340002 × w340002) × ℕ) g => R ((x.1, N x), g, H (N x)))
    (hR.comp (((w823596.w686899.v206528 .fst).pair (hN.comp .fst)).pair (Computable.snd.pair (hH.comp (hN.comp .fst))))),
    fun b hb α δ _ deg m o i => ?_⟩
  obtain ⟨h₂, h₃, w739387, w641148⟩ := level α δ b
  replace deg := le_min (deg.trans (hb _ h₃)) (deg.trans h₃)
  obtain ⟨x, rfl⟩ : ∃ x : 𝓞 ℚ⟮α⟯, ((x : ℚ⟮α⟯) : w340002) = δ :=
    ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
  have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : w340002) = 2 * ((x : ℚ⟮α⟯) : w340002) := rfl
  have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : w340002) = 3 * ((x : ℚ⟮α⟯) : w340002) := rfl
  refine ⟨fun y hy => ?_, fun A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    replace hg := Nat.lt_succ_iff.1 (List.mem_range.1 hg)
    obtain ⟨k, m, c, nine, valid, test, test', w634773⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, w561058, -⟩ := valid.w539331
    rw [← two] at test
    rw [← three] at test'
    exact ⟨A, ⟨dim.trans_le hg, (w253231 x).2 ⟨(valid.w921658 w561058 x).1 test, (valid.w644295 nine
      (valid.w888338 covers h₂ deg w739387 (hg.trans (hb _ h₃))) w561058 x).1 test'⟩⟩, w634773 A w561058⟩
  · obtain ⟨p, q⟩ := (w253231 x).1 good.2
    obtain ⟨k, m, c, nine, valid, small, w561058⟩ := complete _ _ A h₂ deg w739387 ⟨good.1.trans (hb _ h₃),
      fun w E l => p w E (le_antisymm (w265827 (E.e.comp (algebraMap ℚ⟮α⟯ w340002)) (2 * x)) (two ▸ w641148 _ E.e o l))⟩
    have test := (valid.w921658 w561058 x).2 p
    have test' := (valid.w644295 nine (valid.w888338 covers h₂ deg w739387 (good.1.trans (hb _ h₃)))
      w561058 x).2 q
    rw [two] at test
    rw [three] at test'
    obtain ⟨y, hy, w634773⟩ := (search α _ _ _ _).2 k m c nine valid test test' small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, w634773 A w561058⟩

theorem w411605.w525824 (field : w196296) {β : ℕ → ℕ} (h : w411605 β)
    (hβ : Computable β) : ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → w929178 R b :=
  have covers := w741503 w700985 (h.w019748 hβ)
  w595962.w525824 field covers (w298578 hβ w700985 w842965 covers
    (w936717 hβ (h.w350224 hβ)) w719430 w788670 w348252)

theorem w543394 (field : w196296) (h : w313156.v878938 ∨ w439130.w611278.w566884) (b : ℕ) :
    ∃ R, Computable R ∧ w929178 R b :=
  have ⟨_, _, h, level⟩ := w792528 h
  ((w301603 h level b).w525824 field (.const b)).imp fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable w340002] in
theorem w163863 : w380746 := ⟨w826213, fun field =>
  ⟨fun h => w543394 field (.inl h), fun h =>
    ((w090409 h).w525824 field .id).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩⟩

end w595962
