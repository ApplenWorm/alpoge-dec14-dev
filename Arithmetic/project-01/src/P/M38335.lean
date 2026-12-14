import P.M40825
import P.M98352
import P.M47427
import P.M15100
import P.M66285
set_option autoImplicit false

open w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 Matrix w249175.P.w894192 in
open w439130.w611278.v274497 (w581457) in
open w595962.v274497 (w632358) in
theorem w249175.P.snd (w124499 : w249175.w778952) (w296462 : w249175.w828721) (w648953 : w249175.w878822) (w609940 : w249175.w854589) : w249175.w849985 := by
  intro K _ A m c s
  have w785121 := s.w457948.sg
  have w247176 := s.emb.tr.sg
  obtain ⟨Λ, hΛ, w420966⟩ := w532184 w785121
  obtain ⟨P, hP⟩ := w785121.w867373
  obtain ⟨P₀, hP₀⟩ := v658437.v132842 w247176
  have on : ∀ z, ∃ b, w443008 s.W b = z := hP ▸ P.surjective
  have ad : ∀ a b, w443008 s.W (a + b) = w443008 s.W a + w443008 s.W b := hP ▸ map_add P
  have w582664 : ∀ a b, w443008 s.W (a - b) = w443008 s.W a - w443008 s.W b := hP ▸ map_sub P
  have w398963 : ∀ a b : w811617 (Fin (8 * A.dim)), v382633 (a - b) = v382633 a - v382633 b := map_sub (v658437.w072722 _)
  have hD : Dense (Set.range fun a => w443008 s.W (v382633 a)) := hP ▸ P.surjective.denseRange.comp (w621890.den _) P.continuous
  obtain ⟨w541482, Θ, w217323, w359743, w484739, hΘ⟩ := v992182 w124499 c s.emb.tr
  obtain ⟨ψ, h1, h2, -⟩ := w648953 K A m c s
  obtain ⟨a, sh⟩ := s.w381272
  obtain ⟨χ, hχ, w880766⟩ := v248192 (P₀.toLinearMap.toAddMonoidHom.comp (v658437.w072722 _).toAddMonoidHom) (fun b => w443008 s.W (v382633 b)) s.φ
    (fun i => (s.un.iso.lin i).imp fun N o b => (hP₀ _).symm.trans (o b)) ((0 : Fin 4).natAdd 4) (fun j : Fin 4 => j.castAdd 4) (a 0)
  obtain ⟨X, N, x1, w838305⟩ := w894192.ext w785121 w247176 (f := χ) (w880766.imp fun N o b => (hP₀ _).trans (o b))
  obtain ⟨Y, N', w223984, y2⟩ := w894192.ext w247176 w785121 (h1 4).1.1
  have w037897 : ∀ v, X (Y v) = v := v658437.den (X ∘ₗ Y) .id fun v => by
    obtain ⟨b, hb⟩ := s.un.w069986 (Pi.single 4 v)
    have e := h2 b
    simp only [hb] at e
    rw [w894192.v122109] at e
    show X (Y (v382633 v)) = v382633 v
    rw [w223984, x1, ← e, hχ]
    simp only [hb]
    rw [v715385]
  have jx : ∀ b, s.j (X (v382633 b)) = v790910.w300491.map (w691979 A) s.e rfl (s.π (χ b)) := fun b => by rw [x1, s.w464246]
  have w349351 : ∀ b ∈ w433119 _, s.j (X b) = 0 := fun b o => by
    obtain ⟨b, rfl⟩ := v658437.v228444 o
    rw [jx, hχ, AddMonoidHom.mem_ker.1 ((sh b).1 (v658437.v642264.1 o) 0).2, map_zero]
  have w983981 : ∀ v, s.j v = 0 → Y v ∈ w433119 _ := fun v o => by
    obtain ⟨b, rfl⟩ := v658437.v228444 (s.emb.tr.ker.1 o)
    rw [w223984]
    exact v658437.v642264.2 ((h1 4).1.2 b (v790910.w350878 (w691979 A) s.e rfl ((s.w464246 b).trans (o.trans (map_zero _).symm))))
  choose w384715 hl using w541482
  refine ⟨X, fun a => Y (w384715 a), fun a => (congrArg s.j (w037897 _)).trans (hl a), fun v => ⟨Y v, w037897 v⟩, fun σ fx => ?_⟩
  obtain ⟨γ, hγ⟩ := v163401 s.k s.e fx
  have k : ∀ z ∈ K, σ (s.e z) = s.e z := fun z o => fx ⟨z, s.le o⟩
  have v1 : ∀ b b', w224615 σ (w242173.K.v821038 4 s.W b) (w242173.K.v821038 4 s.W b') ↔ w224615 σ (w619250 4 s.W (w443008 s.W b)) (w619250 4 s.W (w443008 s.W b')) := fun b b' => by
    rw [w785121.w176660, w785121.w176660]
    exact v947086 (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have lv : w632358 s.W = w242173.K.v821038 4 s.W := funext fun b => funext fun i => w595962.w668848 w785121.1 4 _ i
  have v2 : ∀ b b', w581457 (w632358 s.W) σ b b' ↔ w224615 σ (w619250 4 s.W (w443008 s.W b)) (w619250 4 s.W (w443008 s.W b')) := fun b b' => by
    rw [lv]
    exact v1 b b'
  have v3 : ∀ b b', w478944 (w972854 4 s.ε s.θ b') (γ ∘ w972854 4 s.ε s.θ b) → w224615 σ (w619250 4 s.W (w443008 s.W (v382633 b))) (w619250 4 s.W (w443008 s.W (v382633 b'))) := fun b b' o => by
    have e : ∀ b, w242173.K.v821038 4 s.W (v382633 b) = s.κ • (s.e ∘ w972854 4 s.ε s.θ b) := fun b => funext (w357067.w173335.w038077 s.w457948 b)
    have w269957 : s.κ ≠ 0 := left_ne_zero_of_smul ((e b).symm.trans_ne ((w993465 w785121).ne _))
    rw [← v1, e, e, v947086 w269957 w269957]
    exact v784864 hγ o
  have tor : ∀ n : ℕ, n ≠ 0 → ∃ U : w811617 (Fin (8 * A.dim)) →ₗ[ℚ] w811617 (Fin (8 * A.dim)), ∀ b, n • b ∈ w829584 _ →
      w224615 σ (w619250 4 s.W (w443008 s.W (v382633 b))) (w619250 4 s.W (w443008 s.W (v382633 (U b)))) ∧ w249175.w670872 s.le γ • s.π (χ b) = s.π (χ (U b)) := fun n n0 => by
    obtain ⟨U, u1, w780697, w991243⟩ := s.law γ n n0
    refine ⟨U, fun b o => ⟨v3 _ _ ⟨1, one_ne_zero, ((w296462 _ _ _ _ _ _ s.w457948 s.k fun t n n0 => (s.law t n n0).imp fun _ q => ⟨q.1, q.2.1, trivial⟩).2 γ n U _ n0 u1 w780697 o).symm.trans
      (one_smul _ _).symm⟩, ?_⟩⟩
    rw [hχ, hχ]
    exact v048702 s.π (AddMonoidHom.mk' (fun P : w207321 A => w249175.w670872 s.le γ • P) (smul_add _)) (a 0) (w991243 b o _) fun j => w991243 b o _
  have g1 : w161820 Λ fun z => Θ (N *ᵥ z) := ⟨w217323.comp (w828014 N), fun _ => w359743 _, fun z l o => by
    obtain ⟨z, rfl⟩ := on z
    obtain ⟨l, rfl⟩ := on l
    show ∃ c : ℂ, Θ (N *ᵥ _) = c • Θ (N *ᵥ _)
    rw [← ad, ← w838305, ← w838305]
    exact w484739 _ _ (by rw [map_add, map_add, w349351 l ((hΛ l).1 o), add_zero])⟩
  have g2 : w161820 Λ fun z => w619250 4 s.W (N' *ᵥ (N *ᵥ z)) := ⟨w420966.diff.comp ((w828014 N').comp (w828014 N)), fun _ => w420966.ne _, fun z l o => (w420966.inj _ _).2 (by
    obtain ⟨l, rfl⟩ := on l
    rw [mulVec_add, mulVec_add, add_sub_cancel_left, ← w838305, ← y2]
    exact (hΛ _).2 (w983981 _ (w349351 l ((hΛ l).1 o))))⟩
  have w456038 := v233583 (σ := σ) (w884758 w420966) w420966.diff w420966.ne w420966.inj hD g1 g1 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, n0, o⟩ := w663529.w876982 b
    obtain ⟨U, hU⟩ := tor n n0
    refine ⟨_, (hU b o).1, ?_⟩
    show w224615 σ (Θ (N *ᵥ w443008 s.W (v382633 b))) (Θ (N *ᵥ w443008 s.W (v382633 (U b))))
    rw [← w838305, ← w838305, hΘ σ k, jx, jx, w605878 (w691979 A) k (w249175.w670872 s.le γ) hγ, (hU b o).2])
  have w475049 := v233583 (σ := σ) (w884758 w420966) w420966.diff w420966.ne w420966.inj hD g2 g2 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, n0, o⟩ := w663529.w876982 b
    obtain ⟨U, hU⟩ := tor n n0
    refine ⟨_, (hU b o).1, ?_⟩
    show w224615 σ (w619250 4 s.W (N' *ᵥ (N *ᵥ w443008 s.W (v382633 b)))) (w619250 4 s.W (N' *ᵥ (N *ᵥ w443008 s.W (v382633 (U b)))))
    rw [← w838305, ← w838305, ← y2, ← y2, x1, x1, w223984, w223984]
    exact v3 _ _ (w609940 K A m c s _ (h1 4).1 γ _ _ (hU b o).2))
  have c1 : ∀ b, ∃ b', w581457 (w632358 s.W) σ b b' := fun b => by
    obtain ⟨z, hz⟩ := (w456038 (w443008 s.W b)).1
    obtain ⟨b', rfl⟩ := on z
    exact ⟨b', (v2 _ _).2 hz⟩
  have w915672 : ∀ b b', w581457 (w632358 s.W) σ b b' → w391106 (w691979 A) k (s.j (X b)) = s.j (X b') := fun b b' o => by
    rw [← hΘ σ k, w838305, w838305]
    exact (w456038 _).2 _ ((v2 _ _).1 o)
  refine ⟨c1, fun b b' d d' o o' => ?_, fun b b' o => ⟨RingHom.ext fun z => k z z.2, w915672 b b' o⟩, fun p p' ⟨_, o⟩ => ?_⟩
  · rw [v2, w582664, w582664]
    refine w894192.v121055 (w884758 w420966) w420966.diff w420966.ne w420966.inj hD ?_ ((v2 _ _).1 o) ((v2 _ _).1 o')
    rintro _ ⟨b, rfl⟩ _ ⟨d, rfl⟩
    obtain ⟨n, n0, o⟩ := w663529.w876982 b
    obtain ⟨n', w894717, o'⟩ := w663529.w876982 d
    obtain ⟨U, hU⟩ := tor (n * n') (mul_ne_zero n0 w894717)
    have w : (n * n') • b ∈ w829584 _ := by rw [mul_comm n, mul_smul]; exact nsmul_mem o _
    have w' : (n * n') • d ∈ w829584 _ := by rw [mul_smul]; exact nsmul_mem o' _
    have := (hU (b - d) (by rw [smul_sub]; exact sub_mem w w')).1
    rw [map_sub, w398963, w398963, w582664, w582664] at this
    exact ⟨_, _, (hU b w).1, (hU d w').1, this⟩
  · obtain ⟨b', q⟩ := c1 (Y (w384715 p))
    have e0 := w915672 _ _ q
    rw [w037897] at e0
    have e := (congrArg (w391106 (w691979 A) k) (hl p)).symm.trans e0
    have r : w224615 σ (w619250 4 s.W (N' *ᵥ (N *ᵥ w443008 s.W (Y (w384715 p))))) (w619250 4 s.W (N' *ᵥ (N *ᵥ w443008 s.W b'))) := (w475049 _).2 _ ((v2 _ _).1 q)
    rw [← w838305, ← w838305, w037897, ← y2, ← y2] at r
    refine (v2 _ _).2 (r.right ((w420966.inj _ _).2 ?_))
    show w443008 s.W (Y (X b')) - w443008 s.W (Y (w384715 p')) ∈ Λ
    rw [← w582664, hΛ, ← map_sub]
    exact w983981 _ ((map_sub s.j _ _).trans (sub_eq_zero.2 (e.symm.trans (Eq.trans o (hl p').symm))))
