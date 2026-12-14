import P.M08415

noncomputable section
namespace w439130.w906888.w731238.w853034
open w357961.w560388.w846893 w357961.w560388.w846893.w062986 MvPolynomial

theorem w863282 (h : w895309) : w610607 := by
  intro p _ ι _ _ dep K _ _ _ c hc N hN
  obtain ⟨t, ht, w250137, w592256⟩ := w160280 (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, w860469, w107972⟩ := ht.v343950
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have w579418 : ∀ I l i, dep l ≤ i → p ^ i ≤ w731930 p I l → T.coeff I = 0 := fun I l i hi hI => by
    apply hf
    rw [w860469, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [w250137]
    exact w408990 (hN.trans (w240040 ((Nat.pow_le_pow_right hp1 hi).trans hI))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, w728137⟩ := hT.w211147 hc K (Finset.univ.sup dep) fun I l => w579418 I l _ (hM l)
  have w221587 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact w579418 I l i hi (by rw [hI, Pi.single_eq_same])
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hgr : v897839 p K ν T := w728137 ▸ w375384 hp w221587 _
  have hε : ∀ I, ((w312937 p K N).comp f.toLinearMap) (T.coeff I) = v325187 p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, w860469, w431219, ← w797683 (p := p), ← w250137]
    rfl
  refine ⟨_, w504471 hT hν hgr _ hε, fun y B M hB => ?_⟩
  have he : f (gen dep K ν (v908241 dep c K y)) = val t y := by
    rw [h p dep c K A ν _ hc.zero w221587 hM y, ← w728137, ← w107972]
  have hinv : ∀ y y' : w300491 p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' hy Q => by
    apply Subtype.ext
    rw [w592256, w592256, ← w150186, hy, w540329, AlgHom.id_apply]
  rw [← w475245 (w592256 y) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, w811174]

end w439130.w906888.w731238.w853034
