# Modules in `SevenColors`

| File | Content |
|---|---|
| `System.lean` | Local systems with anchors on an open interval: duality, restriction, blocked anchors |
| `Kette.lean` | Uniform maximal chains in the subsets of a finite set |
| `Kosten.lean` | Weighted cost of a single colour |
| `Haupt.lean` | Main exclusion theorem: weights and one finite check rule out a system |
| `Letzter.lean` | Cost of a colour counted by its last hit |
| `Mehrheit.lean` | Majority colour on seven-sets; three colours on twelve points |
| `Anker.lean` | Anchor statements and their restriction to smaller regions |
| `Anker2.lean` | Anchor statements for two, three and four colours |
| `Anker3.lean` | Steps to the anchor statements (5,3) and (6,4) |
| `Anker4.lean` | The anchor statements (6,3) and (7,4) from two exclusions |
| `Anker52.lean` | Five colours in dimension 18 and the anchor statement (5,2) |
| `Fuenf.lean` | Weight certificates for five colours |
| `Sechs.lean` | Weight certificates for six colours |
| `Zeilen.lean` | Weight certificates for seven colours and for smaller statements |
| `Zeile5.lean` | One certificate for seven colours with an additional charge |
| `Abstieg.lean` | Descent between dimensions for seven colours |
| `Rest7.lean` | Remaining overlaps for seven colours; dimensions 18 and 20 |
| `Edges.lean` | Edge counts in a three-coloured complete graph on 18 points |
| `Fact.lean` | Two local facts on six-sets, by degree counts |
| `Local.lean` | A common majority colour for good six-sets and facts on the other colours |
| `Major.lean` | The majority colour is the same on all good six-sets |
| `Cores.lean` | Thin five-sets without edges of the third colour: their cores |
| `Single.lean` | Thin five-sets with exactly one edge of the third colour |
| `Joined.lean` | The case of that edge with a point joined to both its ends |
| `ThinFive.lean` | Bound of 1150 thin five-sets |
| `Gemeinsam.lean` | Six colours, dimension 18, with exactly one common anchor |
| `Graph17.lean` | Graph obstruction on seventeen points |
| `Oben.lean` | The upper boundary of a colouring and the descent from it |
| `Zwanzig.lean` | Count on twenty points and the step from three anchors to two |
| `Elf.lean` | An incidence count on twenty-one points |
| `Elfer3.lean` | Some dual singleton is not of the top colour, for (6,3) and (7,4) |
| `Diagonale.lean` | Step from two anchors to colourings of the full cube |
| `Ramsey45.lean` | Upper bounds 16 and 20 for four and five colours (`D₆`) |
| `Lokal17.lean` | The local three-colour systems and the reduction of the anchor statement (7,3) |
| `Sieben.lean` | Anchor statements used for seven colours |
| `Schluss7.lean` | From the anchor statements to the value 28; lower bound; independent formulation |
| `Formel.lean` | Values up to six colours, and seven colours under one local exclusion |
| `Dreier.lean` | Local rules that pass to subsets of the points; step from four anchors to three |
| `Paarschritt.lean` | Step from three upper anchors to two |
| `Paarvier.lean` | The exclusion of these rules on `n` points, as a property of `n`; the local system of three upper anchors |
| `Neun.lean` | Two colours on nine points |
| `Zehn.lean` | Every ten points carry all three pair colours; soundness of the checker |
| `ZehnKopf.lean` | Checker and patterns for the search on ten points (generated) |
| `ZehnBaum.lean` | All patterns of the search on ten points are refuted (generated) |
| `ZehnBaumA.lean` to `ZehnBaumC.lean` | Search trees for ten points (generated) |
| `Mehr9.lean` | One colour is the majority on every nine points |
| `Mehr9Kopf.lean` | Checker and patterns for the search on nine points (generated) |
| `Mehr9Regel.lean` | Soundness of that checker |
| `Mehr9Stufe.lean` | No mixed seven-set with at most two pairs of the third colour |
| `Mehr9GKopf.lean` | Checker for the last step with a fixed graph (generated) |
| `Mehr9GTafel.lean` | States used by the trees with a fixed graph (generated) |
| `Mehr9Graph.lean` | Soundness of that checker and the weighting that ends each graph |
| `Mehr9BaumA.lean` to `Mehr9BaumH.lean` | Trees for the mixed seven-sets (generated) |
| `Mehr9BaumI.lean` to `Mehr9BaumR.lean` | Trees with a fixed graph (generated) |
| `Mehr9Alle.lean` | The generated trees put together (generated) |
| `Mehr9Ende.lean` | Every graph of the third colour is excluded (generated) |
| `DrittWelt.lean` | Majority and minority colours; counting pairs |
| `DrittLokal.lean` | Small configurations excluded in the graph of a minority colour |
| `DrittFuenf.lean` | At most five pairs of a minority colour on five points |
| `DrittStern.lean` | The star bound around points of degree at least four |
| `DrittGraph.lean` | Graph lemmas for independence number at most eight |
| `DrittPunkte.lean` | A graph that satisfies the conditions `Lok` of `DrittLokal` and has independence number `s ≤ 8` has at most `3s` points |
| `DrittGleich.lean` | With exactly `3s` points, triangles are forced |
| `DrittDreieck.lean` | With exactly `3s` points, the graph splits into triangles |
| `DrittKopf.lean` | Checker for the search on eleven points |
| `DrittRegel.lean` | Soundness of that checker |
| `DrittTafel.lean` | Tables for eleven points (generated) |
| `DrittCodes.lean` | Patterns for eleven points (generated) |
| `DrittBaumA.lean` to `DrittBaumE.lean` | Search trees for eleven points (generated) |
| `DrittBaum.lean` | All patterns of the search on eleven points are refuted (generated) |
| `DrittAlpha.lean` | At most eight points are independent in a minority colour |
| `DrittSchluss.lean` | The local exclusion on 24 points, given the search on eleven points |

# Modules in `TenColors`

A star stands for the rest of the file name. In the comments and below, B(k;l,h) is the statement of Section 8.4 of the article: there is no D₆-free coloring of the subsets of a set with d = 4k + 6 − 2l − 2h points, other than the empty and the full set, with k given colors, of which l are lower and h upper anchors and those given as both are common anchors. In Lean this is `∀ s, Aus k d l h s`, where `s` is the number of common anchors. Some files also contain statements under the hypothesis `Lokal17`, a statement about 17 points that is not proved in this package. The final theorems do not use it.

| Files | Content |
|---|---|
| `DrittEnde` | Consequences of the local exclusion on 24 points; the reduction for eight colors to one common anchor |
| `Dreisatz`, `Qfaelle`, `Qeins`, `Qzwei` | The induction on the number of colors and its reduction to B(k;3,3) |
| `Preis*`, `Schluss*` | Colorings in the smallest dimension that violate the bound, and counting arguments for them |
| `Acht`, `Acht3`, `Zwei8*` | B(8;4,4) with zero, four, three and two common anchors |
| `Eins8*` | B(8;4,4) with one common anchor: rules for small sets and for pairs with new colors |
| `ZNEnden`, `ZNDeckung`, `ZNFrei`, `ZNOben`, `ZNAcht` | B(8;4,4) with one common anchor: the free rank, the two sets of weights, and R₈ = 32 |
| `ZNStufen`, `ZNTief`, `ZNGruppe`, `ZNStamm`, `ZNPreis*`, `ZNRechnung`, `ZNBlatt`, `ZNBlock`, `ZNZahlen` | General steps between dimensions and general chain weights |
| `ZNWort`, `ZNWortBeweis`, `ZNR12*`, `ZNZ12*`, `ZNZwoelf` | Dimension 12, by words of colors along chains |
| `ZNG14*`, `ZNMehr*`, `ZNVierGraph` | Dimension 14, by counting graphs on six points |
| `ZNM17*`, `ZNM19*`, `ZNM20*`, `ZNM22*`, `ZNR18*`, `ZNR22*`, `ZNZ16`, `ZNZ18*`, `ZNZ20`, `ZNZ28`, `ZNQ18X3`, `ZNVier` | Single cases in the dimension given by the number in the name |
| `ZNQ`, `ZNFolgen`, `ZNBaum`, `ZNZBaum`, `ZNNeun` | The cases put together |
| `ZNG26*`, `ZNV28*` | The last case for nine colors, in dimension 26, and a related case in dimension 28 |
| `ZNFeld*` | Colorings on 21 points that satisfy (F1) to (F5), and the reduction of nine colors to them |
| `L21*` | There is no such coloring on 21 points, and R₉ = 36. The files `L21D11*` and `L21D12*` contain search trees |
| `Z10*` | B(10;4,3) and R₁₀ = 40. The files `Z10U*` contain weights, `Z10Tafel`, `Z10Tabelle` and `Z10Muster` the patterns for step 5 in Section 8.4 |

# Modules in `ExplicitBound`

| Files | Content |
|---|---|
| `ZLMinimal`, `PreisSchraeg` | A violation in the smallest dimension and its loss inequality (Section 9.1) |
| `ZLFenster`, `ZLPreisRang`, `ZLPreisFolge`, `ZLAnker`, `ZLAnkerNeu`, `ZLRang*` | Weights along random chains and the lower bound for the dimension (Section 9.1) |
| `ZLBlock*`, `ZLArm`, `ZLAuslicht`, `ZLVorrat*`, `ZLVorwahl`, `ZLAbdeckung`, `ZLAbfall`, `ZLAbzug`, `ZLEinzel`, `ZLHarm`, `ZLStetig`, `ZLMittel`, `ZLZiehen`, `ZLUnabhaengig` | Poor sets (Section 9.2) and averages over random subsets |
| `ZLSchraeg`, `ZLSatt`, `ZLScharf`, `ZLTrio`, `ZLZweiDach`, `ZLClique`, `ZLTests`, `ZLTabellen`, `ZLKurztafeln`, `ZLSechsTafeln`, `ZLTeile`, `ZLTeil32R*`, `ZLTeil65R*` | Stars with common leaves (Section 9.3) and their tables |
| `ZLForm*`, `ZLGraphForm`, `ZLListen`, `ZLDaten*`, `ZLSechs`, `ZLSechsBasis`, `ZLSechsMittel`, `ZLSechsPreis`, `ZLMehr*`, `ZLAcht`, `ZLZeuge`, `ZLBogen*`, `ZLDirekt*`, `ZLVier`, `ZLZwei`, `ZLDrei` | Graphs on at most six points and the sets of four and six points that they saturate |
| `ZLM0*`, `ZLM1*`, `ZLM2*`, `ZLM3*`, `ZLM4*`, `ZLM5*` | One group of files for each of six graphs on six points: forms, tables and the resulting inequality |
| `ZLKuerz*`, `ZLKappen*`, `ZLProfil*`, `ZLMoment`, `ZLKantenGrad`, `ZLKopplung`, `ZLQuer`, `ZLStein*`, `ZLSchatten`, `ZLTausch`, `ZLPaare`, `ZLSeiten`, `ZLSpur`, `ZLSperren`, `ZLSchicht`, `ZLMarken`, `ZLLast`, `ZLLoeschen`, `ZLRand*`, `ZLRegeln`, `ZLLokalH`, `ZLHoch`, `ZLZone*`, `ZLZugPreis`, `ZLKlein` | Removing pairs and bounds for the number of pairs in colors of small degree |
| `ZLGebiet`, `ZLKontakt`, `ZLMaximal`, `ZLGrossgrad`, `ZLGrad*`, `ZLGrenze*`, `ZLVor`, `ZLSchnitt`, `ZLVergleich`, `ZLRechnung`, `ZLZeilen`, `ZLFolgen*` | The largest degree (Section 9.4), with tables |
| `ZLAusGross`, `ZLAusKlein`, `ZLEnde`, `ZLEigen` | The cases (i) and (ii) excluded, and the bound 4k + 999430 |
| `ZLHomogen`, `ZLAuswahl`, `ZLMuster`, `ZLStufen`, `ZLStufeEins` | An earlier and weaker explicit bound, whose lemmas are partly used above |
