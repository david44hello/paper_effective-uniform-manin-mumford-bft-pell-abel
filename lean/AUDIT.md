# Kernel axiom audit

Lean reported dependencies for 57 distinct declarations in 21 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 40.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `EffectiveUniformMM.IsPrincipal.isIgusaFourEight` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.ad_w_cubic` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.exists_expAd` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.exists_lieEquiv_of_parameters` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.exp_ad_ofVec` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.finrank_eigenspace_baseMu` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.fixesCenter_iff` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.four_smul_lie_baseJ_sq` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.killingForm_cartan_neg` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.killingForm_ofSp` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.killingForm_w` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.killingForm_w_eq_zero_iff` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.lie_baseJ_cubed` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.lie_ofSp_ofCen` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.lie_ofVec_cubed` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.lie_vec_lie_baseJ` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.lie_w_ofCen` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.lie_w_ofSp` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.lie_w_ofVec` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.JacobiLie.parameters_of_congr` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.abel_elementary` | 6, 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.abel_pell` | 6, 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.abs_structureConstant_le_two` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.card_mul_lt_datumBound` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.card_symplecticGroup_le` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.eval_bind₁_skewSubst` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.exists_admissible_thetaNull_eq_zero` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.exists_bidegree_three_one` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.exists_conj_eight` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.exists_conj_four` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.exists_jacobiBasis` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.exists_quartic_thetaNull` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.finrank_jacobiLie` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.grid_covering` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.hodgeVolume_eq` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.hodgeVolume_le` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.hodgeVolume_one` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.hodgeVolume_rational` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.hodgeVolume_three` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.hodgeVolume_two` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.isWeightedHomogeneous_bind₁_skewSubst` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.kummer_coset_iff` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.kummer_full` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.kummer_parity` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.levelTheta_add_period` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.levelTheta_four_add_mul_sub` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.not_reducible_of_admissible_ne_zero` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.pell_degrees` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.pell_logDeriv` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.pin_add_sub_iff` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.pin_iff` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.rank_le_datumBound` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.thetaPoint_add_period` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.theta_add_mulVec` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.theta_half_mul_theta_half` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.theta_half_sq` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `EffectiveUniformMM.theta_half_sq_add_period` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
