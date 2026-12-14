module
public import P.M69832
public import P.M61718
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open w439130.V.w618655

theorem w377991 (g : ℕ) : w277345 g ≤ (g + 2) ^ 2 := by
  unfold w277345
  have h := Nat.div_le_self (g * (g + 1)) 2
  nlinarith

theorem w844047 {G : ℕ → ℕ} (hG : w767388 G) (g M : ℕ) : w277345 g ≤ G (g + M) := by
  refine (w377991 g).trans ((Nat.pow_le_pow_left (by omega : g + 2 ≤ g + M + 2) 2).trans ?_)
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

theorem w888144 {𝒞 : Cone} {s s' : ℕ} (hs : s ≤ s') (h : 𝒞.w016848 s) : 𝒞.w016848 s' := by
  obtain ⟨w083519, q, hI, hc, w480907, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, w572590⟩ := h
  have hz : ((s : ℤ)) ≤ s' := by exact_mod_cast hs
  refine ⟨w083519, q, hI, hc.trans hs, fun G hG => ⟨(w480907 G hG).1.trans hs, fun a => ((w480907 G hG).2 a).trans hz⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hs, fun k => ⟨((hq y).2.2.2 k).1.trans hs,
      fun a => (((hq y).2.2.2 k).2 a).trans hz⟩⟩, hθ.trans hs, hη.trans hs, hΦ.trans hs, hA.trans hs,
    fun y => (hwt y).trans hs, hk.trans hs, fun f => ⟨(hW f).1.trans hs, fun a => ((hW f).2 a).trans hz⟩,
    fun α => ⟨(hΔ α).1.trans hs, fun a => ((hΔ α).2 a).trans hz⟩,
    fun α i => ⟨(w572590 α i).1.trans hs, fun a => ((w572590 α i).2 a).trans hz⟩⟩

theorem w382079 : w321922 := by
  intro w274414 M₁ M₂ G G' hGG' hL hR w990265 hpres hcone w114966 g hg
  have w864562 : w767388 G := hGG'.1
  refine ⟨Nat.mul_pos (hL g hg).1 (hR g).1, fun M hM hdvd => ?_⟩
  have w378092 : w131898 g M := (hL g hg).2 M hM ((Dvd.intro _ rfl).trans hdvd)
  have hrel : w031002 g M (G (g + M)) := (hR g).2 M hM ((Dvd.intro_left _ rfl).trans hdvd)
  have h0 : g + M ≤ G (g + M) := (w767388.v269580 w864562 _).le
  have w692249 := w990265 g M (G (g + M)) w378092 h0 hrel
  obtain ⟨P, hP⟩ := hpres g M (G (G (g + M))) w378092 (h0.trans (w767388.v269580 w864562 _).le) w692249
  obtain ⟨T, hT⟩ := hcone g M _ P w378092 hP
  obtain ⟨b, hb, hS⟩ := w114966 g M _ T w378092 hT
  obtain ⟨𝒞, hθ, hsize, hS'⟩ := w274414 g M _ T _ b (G^[5] (g + M)) hT (w767388.v269580 w864562 _).le hS
  have w459465 : 𝒞.w016848 (2 ^ (G^[4] (g + M) + w277345 g)) := hsize
  have hB : ∀ {i x : ℕ}, x ≤ G^[i] (g + M) → i ≤ 99 → x ≤ G' (g + M) := fun hx hi => hGG'.le hx hi
  have hf : w277345 g ≤ G^[4] (g + M) := w864562.up (i := 1) (w844047 w864562 g M) (by norm_num)
  have hsum : G^[4] (g + M) + w277345 g ≤ G^[5] (g + M) := w864562.v707039 le_rfl hf
  have w462571 : 2 ^ (G^[4] (g + M) + w277345 g) ≤ G^[6] (g + M) := w864562.w089393 hsum
  have hsq : 2 ^ (G^[4] (g + M) + w277345 g) * 2 ^ (G^[4] (g + M) + w277345 g) ≤ G^[7] (g + M) :=
    w864562.v904578 w462571 w462571
  have hb' : b ≤ G' (g + M) := hB (i := 5) hb (by norm_num)
  have hp : G^[5] (g + M) ≤ G' (g + M) := hB le_rfl (by norm_num)
  have hc := hB hsq (by norm_num)
  refine ⟨𝒞, hθ, w888144 (hB w462571 (by norm_num)) w459465, ?_⟩
  refine w439130.w611278.w451509.w935150 (fun _ => ?_) (w439130.w611278.w451509.w439115 𝒞 g _ b (G' (g + M)) _ _
    hS' (w439130.w611278.w451509.w295052 w459465) hb' (.inr (.inr (w439130.w611278.w451509.w832374 (by omega)))))
  unfold w439130.w611278.w451509.w484341
  omega

end w439130.w611278.w808686
