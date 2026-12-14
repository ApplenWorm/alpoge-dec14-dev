import P.M72116

namespace w439130.v240138
open w563048.V w749911
open scoped Classical

theorem w331282 (h : w502388) : w097616 := by
  intro K L _ _ _ _ _ _ W hW m Q d hQ hg hd
  obtain ⟨C, hC⟩ := w636393 hd
  obtain ⟨_, ν, hν⟩ := w986700 h hW hQ hg
  obtain ⟨_, ν, hν, ht⟩ := w440322 h hW ν hν
  obtain ⟨f, η, H⟩ := w327372 h hW hd hC ν hν ht
  obtain ⟨e, ind, sp, red, he⟩ := h.lattice K L W hW f H.v159054 (w169090 (2 • (w269440 K f)⁻)) inferInstance
  have H' : ∀ b : Bool, w759782 W Q d C (if b then f⁻¹ else f) (if b then η * f ^ 2 else η) := by
    rintro (_ | _)
    exacts [H, H.v308409 h hW hd hC]
  choose s hs w511153 using fun b => (H' b).v738330 h hW hd hC
  let Δ : w194980 K L m := ⟨_, fun i => η * e i, f, η, s⟩
  have h0 : ∀ y, w130144 W.toSubring Δ.e y ↔ y ∈ w169090 (16 • (C + ∑ j, v749107 (Q j))) ∧ ∀ V ∈ w037300 W f, y / η ∈ V.V := by
    intro y
    obtain ⟨y, rfl⟩ : ∃ x, y = η * x := ⟨y / η, (mul_div_cancel₀ _ H.ne).symm⟩
    rw [H.v674953, mul_div_cancel_left₀ _ H.ne, ← he]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    simp only [Δ, ← mul_smul_comm, ← Finset.mul_sum, mul_right_inj' H.ne]
  have h1 : ∀ b y, w130144 W.toSubring Δ.e y ↔ y ∈ w169090 (16 • (C + ∑ j, v749107 (Q j))) ∧
      ∀ V ∈ w037300 W (Δ.φ b), y / Δ.u b ∈ V.V := by
    rintro (_ | _) y
    · exact h0 y
    · rw [h0]
      change _ ↔ _ ∧ ∀ V ∈ w037300 W f⁻¹, y / (η * f ^ 2) ∈ V.V
      rw [(h.closure K L W hW f H.v159054).2.2.1]
      refine and_congr_right fun _ => forall₂_congr fun V hV => ?_
      simp only [← V.V.valuation_le_one_iff, map_div₀, map_mul, map_pow, w802130 hV, one_pow, mul_one]
  have ring : ∀ b, Δ.ring W.toSubring b = w163803 W.toSubring (Δ.φ b) := fun b => (H' b).w497753 h hW (h1 b)
  have int : ∀ b i, Δ.e i / Δ.u b ∈ w163803 W.toSubring (Δ.φ b) := fun b i => (ring b).le (w551681 ⟨i, rfl⟩)
  have w221971 : ∀ i, Δ.e i / Δ.η = e i := fun i => mul_div_cancel_left₀ _ H.ne
  refine ⟨Δ, H.v159054, ind.map' (LinearMap.mulLeft K η) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ H.ne)),
    fun C' hC' => ?_, fun b => ⟨(h1 b _).2 ⟨?_, fun V _ => ?_⟩, (ring b).ge (w422261 _ _ (w551681 rfl))⟩, int,
    fun b => v666667 h hW (H' b).v159054 (ring b), fun b c hc => ?_, fun b => ?_, fun b => ?_, ?_⟩
  · obtain rfl : C' = C := Finsupp.ext fun P => (hC' P).trans (hC P).symm
    change Submodule.span K (Set.range (LinearMap.mulLeft K η ∘ e)) = _
    rw [Set.range_comp, Submodule.span_image, sp]
    ext y
    exact ⟨fun ⟨x, hx, c⟩ => c ▸ (H.v674953 x).2 hx, fun c => ⟨y / η, (H.v674953 _).1
      (by rwa [mul_div_cancel₀ _ H.ne]), mul_div_cancel₀ _ H.ne⟩⟩
  · refine (w756711 (H' b).ne).2 ?_
    rw [(H' b).div]
    exact nsmul_nonneg (negPart_nonneg _) 2
  · rw [div_self (a := Δ.u b) (H' b).ne]; exact one_mem _
  · obtain ⟨c₁, c₂, c₃, c₄⟩ := hs b c hc
    have c₀ : c.φ = Δ.φ b := c₁
    exact ⟨c₀, c₃, (ring b).ge (c₀ ▸ c₂.1), fun i => c₂.2.1 (c₀ ▸ int b i), c₄⟩
  · rw [ring]; exact w511153 b
  · obtain ⟨β, p, i, a, a', a'', -⟩ := (h.frame K L W hW (Δ.φ b) (H' b).v159054).2.2
    exact ⟨β, p, i, fun j => (ring b).ge (a j), a', a''⟩
  · simp only [ring, w221971]
    exact v757872 h hW H.v159054 (fun i => w221971 i ▸ int false i) red

end w439130.v240138
