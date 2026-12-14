import P.M61647
import P.M87735
import P.M23069

namespace w595962

open w807688 NumberField IntermediateField w217432.w711555

section
variable {K : w870640} [NumberField K] {g k m n : ℕ} {c : w838412 g k m} {A : w589644 K}

omit [NumberField K] in
theorem v699351 {w : w793557 K} (E : v200799 w) (x : 𝓞 K) : ‖E.e (x : K)‖ = 1 ↔ x ∉ w.asIdeal := by
  rw [E.above, not_lt]
  exact ⟨fun h => h.ge, le_antisymm (w265827 (E.e.comp (algebraMap K w340002)) x)⟩

theorem w838412.v225906.w921658 (v : c.v225906 K n) (d : c.w012522 A) (x : 𝓞 K) :
    c.w085875 K ((2 * x : 𝓞 K) : K) ↔ ∀ (w : w793557 K) (E : v200799 w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → w966096 A w := by
  have odd {w : w793557 K} (E : v200799 w) (h : ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1) : ¬ w385141 w 2 := fun o =>
    (v699351 E _).1 h (w.asIdeal.mul_mem_right x (by simpa [w385141] using o))
  refine ⟨fun h w E u => (v.w032898 d w (odd E u)).2 fun E' => ?_, fun h => ?_⟩
  · replace u := (v699351 E' _).2 ((v699351 E _).1 u)
    refine ⟨fun a b => ?_, fun s f l a ha t e i j => h.fixed l a ha t e i j E'.p E'.e s u f⟩
    obtain ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩ := h.w442916 a b E'.p E'.e u
    exact ⟨b', t, e, o⟩
  have key (p : ℕ) [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p) (u : ‖ι ((2 * x : 𝓞 K) : K)‖ = 1) :=
    let E : v200799 (v113605 (ι.comp (algebraMap K w340002))) := ⟨p, ι, fun _ => Iff.rfl⟩
    (v.w032898 d _ (odd E u)).1 (h _ E u) E
  refine ⟨fun a b p _ ι u => ?_, fun l a ha t e i j p _ ι s u f => (key p ι u).2 s f l a ha t e i j⟩
  obtain ⟨b', t, e, o⟩ := (key p ι u).1 a b
  exact ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩

end

variable [Primcodable w340002]

theorem w247468 (field : w196296) : ∃ N : (w340002 × w340002) × ℕ → ℕ, Computable N ∧
    ∀ (α δ : w340002) (b : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ N ((α, δ), b) ∧ b ≤ N ((α, δ), b) ∧
      (discr ℚ⟮α⟯).natAbs ≤ N ((α, δ), b) ∧ ∀ (p : ℕ) [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p), δ ≠ 0 →
        N ((α, δ), b) < p → 1 ≤ ‖ι (2 * δ)‖ := by
  have : w823596.w686899.w064767 := ⟨field.1, field.2⟩
  obtain ⟨S, hS, s⟩ := w823596.w046291.w604295
  obtain ⟨Φ, hΦ, d⟩ := w823596.w680562
  have h : Computable fun x : (w340002 × w340002) × ℕ => (S [x.1.1, 2 * x.1.2]).2 :=
    w823596.w686899.snd (hS.comp (Computable.list_cons.comp (w823596.w686899.v206528 .fst) (Computable.list_cons.comp (field.2.comp (.const 2) (w823596.w686899.snd .fst)) (.const []))))
  refine ⟨_, w823596.w686899.add (w823596.w686899.add (w823596.w686899.add (.const 2) .snd) h) (hΦ.1.comp h), fun α δ b _ =>
    ⟨by dsimp only; omega, by dsimp only; omega, le_add_left (d _ _ (AdjoinSimple.gen ℚ α) ?_ ?_).2,
      fun p _ ι o l => w873333 ι (((s _).2 _).1 ((s [α, 2 * δ]).1 _ (by simp)))
        (mul_ne_zero two_ne_zero o) (by dsimp only at l; omega)⟩⟩
  · exact lift_injective _ (by rw [lift_top, lift_adjoin_simple]; rfl)
  · exact (w823596.w624683 (algebraMap ℚ⟮α⟯ w340002)).1 (((s _).2 _).1 ((s [α, 2 * δ]).1 α (by simp)))

theorem w146936 (field : w196296) {β : ℕ → ℕ} (complete : w429499 β) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → w686115 R b := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := w664449 (fun f => w489642 f) field
  obtain ⟨N, hN, level⟩ := w247468 field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R (((x.1.1, 2 * x.1.2), N x), g, H (N x)), w823596.w686899.v622743
    (w823596.w686899.v377363 (w823596.w686899.add .snd (.const 1)))
    (h := fun (x : (w340002 × w340002) × ℕ) g => R (((x.1.1, 2 * x.1.2), N x), g, H (N x)))
    (hR.comp ((((w823596.w686899.v206528 (w823596.w686899.v206528 .fst)).pair (field.2.comp (.const 2) (w823596.w686899.snd (w823596.w686899.v206528 .fst)))).pair
      (hN.comp .fst)).pair (Computable.snd.pair (hH.comp (hN.comp .fst))))),
    fun b hb α δ _ deg m o i => ?_⟩
  obtain ⟨h₂, h₃, w739387, w641148⟩ := level α δ b
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 ℚ⟮α⟯, (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : w340002) = 2 * δ :=
    ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
  refine ⟨fun y hy => ?_, fun A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨k, m, c, valid, test, w634773⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, w561058, -⟩ := valid.w539331
    exact ⟨A, ⟨dim.trans_le (Nat.lt_succ_iff.1 (List.mem_range.1 hg)),
      hx ▸ (valid.w921658 w561058 x).1 (hx ▸ test)⟩, w634773 A w561058⟩
  · obtain ⟨k, m, c, valid, small, w561058⟩ := complete _ _ A h₂ (le_min (deg.trans (hb _ h₃)) (deg.trans h₃)) w739387
      ⟨good.1.trans (hb _ h₃), fun w E l => good.2 w E (le_antisymm
        (hx ▸ w265827 (E.e.comp (algebraMap ℚ⟮α⟯ w340002)) (2 * x)) (w641148 _ E.e o l))⟩
    obtain ⟨y, hy, w634773⟩ := (search α (2 * δ) _ _ _).2 k m c valid
      (hx ▸ (valid.w921658 w561058 x).2 (hx ▸ good.2)) small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, w634773 A w561058⟩

theorem w914951 (field : w196296) (h : w313156.v878938 ∨ w439130.w611278.w566884) (b : ℕ) :
    ∃ R, Computable R ∧ w686115 R b :=
  have ⟨_, _, h, level⟩ := w792528 h
  (w146936 field ((w301603 h level b).w638277 (.const b))).imp
    fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable w340002] in
theorem w221865 : w631739 := fun field => ⟨fun h => w914951 field (.inl h), fun h =>
  (w146936 field ((w090409 h).w638277 .id)).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩

end w595962
